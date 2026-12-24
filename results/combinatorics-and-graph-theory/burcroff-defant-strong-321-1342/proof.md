# Proof

## The conjecture

 Let
$\operatorname{SAv}_n(321,1342)$ be the permutations $\pi$ for which
both $\pi$ and $\pi^2$ avoid the two indicated patterns. Burcroff and
Defant [@bd Conjecture 7.1], first posed in 2019 and published in 2020,
conjecture that its size is $2F_{n+2}-n-2$ where $F_1=F_2=1$. We use
ordinary permutation patterns, with direct sum denoted by $\oplus$.

::: theorem
**Theorem 1**. *A permutation belongs to
$\operatorname{SAv}_n(321,1342)$ if and only if its indecomposable
direct-sum factors consist of a first singleton or nonidentity cyclic
rotation $$(t+1,\ldots,r,1,\ldots,t),\qquad 1\le t<r,$$ followed by any
sequence of factors $1$ and $21$. Every such permutation powerfully
avoids the two patterns (every positive power avoids both).*
:::

## Indecomposable permutations

 Let $n\ge2$
and $\pi$ be sum indecomposable, with both $\pi$ and $\sigma=\pi^2$
avoiding 321 and 1342. Every excedance is an inversion top (a smaller
entry must occur later), every deficiency an inversion bottom. An entry
cannot be both in a 321-avoider. A fixed point $i$ would either have an
earlier entry exceeding $i$ and a later entry below $i$, producing 321,
or the first $i$ positions would contain exactly $[i]$, giving a
decomposition (at $n-1$ if $i=n$). Thus there are no fixed points. Both
the excedance entries and the deficiency entries increase in their
positional order, since a decreasing pair of either type would give 321.
The first entry is an excedance; all entries after the value $n$ are
deficiencies.

If $n$ occurs first, the remaining entries increase, giving a rotation.
Otherwise take $x$ the largest excedance before $n$ and $y$ the first
entry after $n$ (nonempty by indecomposability). If $x<y$, all entries
before $n$ are smaller than every entry following, since deficiencies
before $n$ are less than $y$; this would yield a proper direct sum just
before $n$. Hence $y<x$. A deficiency $a$ preceding an excedance before
$n$ gives the pattern $a,x,n,y$ of type 1342, because $a<y<x<n$. Thus
before $n$ there is first a nonempty increasing run $A$ of excedances,
then a possibly empty run $B$ of deficiencies. Put $p=\pi(1)$. If $y>p$
then $p,x,n,y$ is again 1342. Thus $y<p$. Any missing integer strictly
between $p$ and $x$ must occur after $n$ (the entries of $B$ are smaller
than $y$), but then produces 1342 with $p,x,n$. Hence $A$ consists of
consecutive integers, and the increasing deficiencies imply
$B=(1,\dots,d)$, where $d+1=y$. The suffix after $n$ is also increasing.
Writing $t=p-1$, $r=x-p+1$, $h=n-1-t-r$ gives the five-block form
$$\pi=(t+1,\ldots,t+r)\,(1,\ldots,d)\,n\,
 (d+1,\ldots,t)\,(t+r+1,\ldots,n-1),$$ where $n=t+r+h+1$, $t,r\ge1$,
$h\ge0$, $0\le d\le t-1$. This preliminary five-block structure also
appears in the related 2026 inversion-count result [@franklin]; we give
its proof to be self-contained.

Put $q=r+d+1$, the position of $n$. The first run has formula
$\pi(i)=t+i$ for $1\le i\le r$; the next run has $\pi(i)=i-r$ for
$r+1\le i<q$. Immediately after $q$ we have $\pi(i)=i-r-1$ for
$q<i\le r+t+1$, and in the final run $\pi(i)=i-1$.

If $h>0$, then $\sigma(q)=n-1$, while $\sigma(n)=t$ if $h=1$ and $n-2$
otherwise. Thus $t\le\sigma(n)<n-1$.

-   If $q>t$, then $j=q-t$ is in the first run (since $q\le r+t$), and
    $\sigma(j)=n$. The positions $j<q<n$ give 321.

-   If $q\le t$, take $j=q+r+1$ in the fourth run, so $\sigma(j)=n$ and
    $j<n$. We have $\sigma(1)=\pi(t+1)=t-r$. Thus $1<q<j<n$ gives values
    $t-r,n-1,n,\sigma(n)$, a 1342 occurrence.

Both contradictions give $h=0$. If now $d>0$, then $\sigma(r+1)=t+1$ and
$\sigma(q)=t$.

-   If $q>t$, again $j=q-t$ lies in the first run and $\sigma(j)=n$.
    Positions $j<r+1<q$ give 321.

-   If $q\le t$, choose $u=\max(d+1,r+1)$. It lies in both $[d+1,t]$ and
    $[r+1,r+d]$, using $d,r\ge1$ and $t\ge r+d+1$. Put $i=u+r+1$; this
    lies in the fourth run, so $\sigma(i)=\pi(u)=u-r\le d<t$. Positions
    $r+1<q<i$ now give 321.

Hence $d=h=0$, exactly a nonidentity rotation. Conversely any rotation
avoids 321, being two increasing runs. It avoids 1342 as every 231 has
the two larger entries in the first run and the smaller third in the
second, so no preceding entry can be smaller than the third. Powers of
rotations are rotations or identities, completing the indecomposable
classification. -2.8ex -0.8ex -.2ex 1.45ex .2exDirect sums and
enumeration The unique indecomposable factorization of $\pi$ induces the
same block intervals for $\pi^2$. Thus each factor is a rotation or
singleton. Pattern 321 is sum indecomposable; pattern 1342 is
$1\oplus231$, with 231 sum indecomposable. Every factor after the first
and its square therefore avoid 231, because each is preceded by a
nonempty block. A rotation of length $r\ge2$ avoids 231 only if its
first increasing high run has length one. It is then $(r,1,\ldots,r-1)$;
for $r\ge3$, its square begins $r-1,r,1$, a 231. Hence every later
factor is $1$ or $21$. Conversely all powers of these allowed factors
have the same avoidance properties, so all positive powers of the direct
sum avoid the two patterns.

For a first factor of size $j$, there is one choice when $j=1$ and $j-1$
choices when $j\ge2$. Tails of size $n-j$ are compositions into ones and
twos, counted by $F_{n-j+1}$. Thus, with $A_0=1$,
$$\sum_{n\ge0}A_n x^n=1+
 \frac{x+x^2/(1-x)^2}{1-x-x^2}.$$ In particular $A_1=1,A_2=2$ and
$A_n-A_{n-1}-A_{n-2}=n-1$ for $n\ge3$. The expression $2F_{n+2}-n-2$ has
these initial values and recurrence, proving the conjecture.

#### Scope.

The stronger powerful-avoidance classification is for this simultaneous
pair of patterns only. The neighboring conjectures and questions are not
addressed.

#### AI Usage.

OpenAI Dot developed the proof and checked the original conjecture and
related five-block classification.

#### AI Reviewers.

Independent mathematical review checked all square-pattern witnesses,
direct sums, and the Fibonacci recurrence.
