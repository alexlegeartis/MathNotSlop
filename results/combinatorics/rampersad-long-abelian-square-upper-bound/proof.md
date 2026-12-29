# A smaller upper bound for avoiding long abelian squares (2004)

## Original question

Narad Rampersad, [*Infinite Sequences and Pattern Avoidance*](https://cs.uwaterloo.ca/~shallit/narad_masters.pdf#page=63), Master's thesis, University of Waterloo (2004), Problem 7.2, printed p. 55. The referenced [Theorem 2.19, p. 28](https://cs.uwaterloo.ca/~shallit/narad_masters.pdf#page=36), states the theorem of Entringer, Jackson and Schatz (1974): a binary word avoiding abelian squares of half-length at least $k$ has length less than $k^2+6k$. The question asks whether this bound can be improved.

An abelian square is a word $uv$ in which $u$ and $v$ are permutations of one another; its half-length is $|u|=|v|$.

**Theorem.** For every integer $k\geq1$, every binary word of length at least $k^2+5k$ contains an abelian square of half-length at least $k$.

## Proof

It is sufficient to treat $n=k^2+5k$ because any longer word has a contiguous factor of that length. Assume that the binary word $w=w_0\cdots w_{n-1}$ is a counterexample. Let

\[
f(i)=\sum_{j=0}^{k-1}w_{i+j}\quad(0\le i\le n-k),
\qquad h(i)=f(i+k)-f(i)\quad(0\le i\le n-2k).
\]

Equal-length binary blocks are permutations precisely when the numbers of ones agree, so $h(i)$ never vanishes.

**Sign change (Entringer–Jackson–Schatz).** We claim that $h$ has a constant sign for every integer in $[a,b]=[2k-1,n-4k+1]$.

If a sign change occurs between $h(i)$ and $h(i+1)$ with $2k-1\le i\le n-4k$, complement the word if necessary so that $h(i)>0>h(i+1)$. Because
\[
h(i+1)-h(i)=w_i-2w_{i+k}+w_{i+2k},
\]
we have $h(i)=1$, $h(i+1)=-1$, $w_i=w_{i+2k}=0$, and $w_{i+k}=1$.

Let $A$ be the distance to the nearest one strictly left of $i$, and $B$ the distance to the nearest one strictly right of $i+2k$. Both lie in $[1,2k-1]$ because the $2k$ positions ending at $i$ and the $2k$ positions starting at $i+2k$ exist and cannot be all zero.

If $A\le B$, extend the two blocks of length $k$ starting at $i$ outward by $A$ letters on each side, preserving their common boundary. The added left part contains exactly one one, and the added right part contains none, since its last index is $i+2k+A-1<i+2k+B$. Thus the count difference $h(i)=1$ is canceled. If $A>B$, instead extend the two blocks starting at $i+1$ outward by $B$ letters on each side. The added left part begins at $i+1-B>i-A$ and contains no ones, whereas the added right part contains the nearest right-hand one. This cancels $h(i+1)=-1$. All extensions are within the word. Both cases give a forbidden abelian square of half-length at least $k$. Therefore the sign is constant, as claimed. This is the original local argument of Entringer, Jackson and Schatz, with the endpoint bounds made explicit.

**Counting refinement.** Complement $w$ if necessary so that $h\ge1$ throughout $[a,b]$. Its length $L=b-a+1=k^2-k+3$ satisfies $L\ge k$. No $k+1$ consecutive values of $h$ can all equal $1$: if they start at $t$, then for $j=t,\ldots,t+k-1$ we have
\[
0=w_j-2w_{j+k}+w_{j+2k}.
\]
The three binary letters must all agree. In particular the first two length-$k$ blocks agree letter by letter, contrary to $h(t)=1$.

Partition the $L$ positions into full groups of $k+1$ consecutive positions and a possible remainder. Each group has a value at least two, so
\[
\sum_{i=a}^b h(i)\ge L+\lfloor L/(k+1)\rfloor.
\]

But since $L\ge k$, telescoping gives
\[
\sum_{i=a}^b h(i)=\sum_{i=b+1}^{b+k} f(i)-\sum_{i=a}^{a+k-1} f(i)\le k^2.
\]
All indices exist: $b+k=n-3k+1\le n-k$. The bound uses $k$ terms in each sum, each in $[0,k]$.

Finally $L=(k-2)(k+1)+5$, so the lower bound is at least $k^2+1$, even for $k=1,2$. This contradiction proves the theorem.

## Related work and scope

- Entringer, Jackson and Schatz, [On Nonrepetitive Sequences (1974)](https://doi.org/10.1016/0097-3165(74)90041-7), Theorem 3, pp. 163–164. The bound $k^2+6k$ and the local sign-change argument are due to them.
- Elyot Grant, [On Avoiding Sufficiently Long Abelian Squares (2010)](https://arxiv.org/abs/1012.0524v1), p. 1. This paper says a better general upper bound remained unknown and proves matching quadratic order through a lower bound. It also records exact small values obtained by Shallit and Rampersad.
- Fici and Puzynina, [Abelian Combinatorics on Words: A Survey (2022)](https://arxiv.org/abs/2207.09937v2), p. 11, cites the older bound.

This note improves the linear term by $k$ for every $k\ge1$. It does not assert optimality, sharpness of the leading quadratic coefficient, or resolution of other thesis questions. No earlier exact general improvement was identified in the sources checked.

## AI Usage and Reviewers

OpenAI Dot developed the counting refinement and manuscript. A separate OpenAI Dot research agent independently checked the mathematical proof, exact original and related work. No formal proof-assistant verification or human review is claimed.
