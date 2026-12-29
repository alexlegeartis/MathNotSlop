# Almost all positions can be fixed in a nonidentity Josephus permutation (2002)

## Historical question

In the final paragraph of [*The Josephus Problem: Once More Around*](https://doi.org/10.1080/0025570X.2002.11953093), Mathematics Magazine 75 (2002), pp. 12–17, Peter Schumer asks: “For \(q>1\) (and not congruent to \(1\) modulo \(L(n)\)), how large (relative to \(n\)) can the number of fixed points be?” Here \(L(n)=\operatorname{lcm}(1,2,\ldots,n)\).

The Josephus permutation \(P(n,q)=(P_1,\ldots,P_n)\) lists the removal order of the labels \(1,\ldots,n\), arranged clockwise on a circle. Starting with label \(1\), count \(q\) positions in the circle of remaining labels, remove the label reached, and resume counting with its successor. At a stage with \(m\) labels, the residue \(q\bmod m\) determines the next removal. In particular, residue \(1\) removes the current first label, and residue \(0\) the last label in the current cyclic order.

The period \(L(n)\) and the general criterion for realizability of Josephus permutations by congruences were already established by Dowdy and Mays ([1989, pp. 126–128](https://combinatorialpress.com/article/jcmcc/Volume%2006/vol-006-paper%2010.pdf)). Schumer uses the Chinese remainder theorem with one exceptional prime stage for a different question about survivors. The construction below uses two exceptional stages to restore the usual cyclic order and localize all moved positions.

Define
\[
F(n)=\max_{\substack{q>1\\q\not\equiv1\pmod{L(n)}}}
    \#\{i:P(n,q)_i=i\},\qquad n\ge2.
\]
There are only finitely many possible permutations, since each step depends on \(q\bmod L(n)\). Moreover \(P(n,q)\) is the identity exactly when \(q\equiv1\pmod{L(n)}\): if the removal order is \(1,\ldots,n\), then at each stage with \(m\) labels the current first label is removed, requiring \(q\equiv1\pmod m\). The converse is immediate.

## Theorem

The maximum possible fraction of fixed positions of a nonidentity Josephus permutation satisfies
\[
\lim_{n\to\infty}\frac{F(n)}n=1.
\]
More precisely, \(F(n)\ge n-(1+o(1))\log n\). This estimate follows just from the prime number theorem.

### A prime-pair construction

Let \(n/2<r<p\le n\) be distinct primes. Each of \(p,r\) occurs with exponent one in \(L(n)\) and divides no other integer in \(1,\ldots,n\). Consequently the three moduli \(p,r,L(n)/(pr)\) are pairwise coprime. By the Chinese remainder theorem, there is an integer \(q>1\) with
\[
q\equiv2\pmod p,\qquad
q\equiv0\pmod r,\qquad
q\equiv1\pmod{L(n)/(pr)}.
\]
Every other stage size \(m\le n\), \(m\notin\{p,r\}\), divides the third modulus, so \(q\equiv1\pmod m\).

Write \(a=n-p+1\) and \(b=n-r+1\). The first \(n-p\) removals are \(1,\ldots,a-1\). When \(p\) labels remain, counting starts at \(a\); residue \(2\) removes \(a+1\) instead of \(a\). All stages until \(r\) labels remain remove the current first label. They thus remove \(a+2,\ldots,b\), if any. At this point the remaining labels, in cyclic order starting at the current first, are
\[
b+1,\ldots,n,a.
\]
At size \(r\), residue \(0\) removes the last label \(a\). Counting resumes at \(b+1\), and every subsequent stage has residue \(1\). The complete order is therefore
\[
P(n,q)=(1,\ldots,a-1,\ a+1,a+2,\ldots,b,a,\ b+1,\ldots,n).
\]
There is one nontrivial cyclic shift, on the consecutive indices \(a,\ldots,b\). Each of these \(b-a+1=p-r+1\) positions moves and every other position is fixed. Hence
\[
F(n)\ge n-(p-r+1).
\]
For example, \(n=8,p=7,r=5,L(8)=840\) and \(q=625\) satisfy the congruences, yielding \(P(8,625)=(1,3,4,2,5,6,7,8)\).

### Uniform relative estimate

By the prime number theorem, the number \(K_n=\pi(n)-\pi(n/2)\) of primes in \((n/2,n]\) is asymptotic to \(n/(2\log n)\). For sufficiently large \(n\), \(K_n\ge2\); the sum of the \(K_n-1\) successive gaps between these primes is less than \(n/2\). Thus there are such primes \(r<p\) with
\[
p-r\le \frac{n/2}{K_n-1}=(1+o(1))\log n.
\]
The construction gives the claimed lower bound, while \(F(n)\le n-2\), since a nonidentity permutation cannot move exactly one position. Dividing by \(n\) and taking the limit proves the theorem.

### A consequence of bounded prime gaps in short intervals

A stronger numerical consequence of the same construction follows from a later theorem. Alweiss and Luo ([2017, Corollary 1.2](https://arxiv.org/abs/1707.05437v1)) show that, for some constant \(d\), every sufficiently large interval \([x-x^{0.525},x]\) contains a pair of consecutive primes differing by at most \(d\). For \(x=n\) this interval lies in \((n/2,n]\) once \(n\) is sufficiently large. Taking that pair in the construction gives \(F(n)\ge n-d-1\), hence \(n-F(n)=O(1)\). This refinement relies on their theorem; the elementary prime-number-theorem argument above already answers Schumer's relative-size question.

No formula for the exact maximum at each finite \(n\) is asserted.

## Related Work

The original question appears in the final paragraph on p. 17 of Schumer's paper. Two indexed copies of the article agree on the statement and bibliographic details. A direct publisher PDF was unavailable. The prior congruence criterion and the isolated example attributed by Herstein and Kaplansky to Michael O'Nan do not give the uniform relative-size estimate. No equivalent answer was found in the literature and public proof catalogues examined; this is a scoped priority check, not an absolute claim.

## AI Usage

Research led by OpenAI Dot; the argument was developed and written with AI assistance.

## AI Reviewers

The mathematical argument, original question and scoped priority were independently reviewed by a separate AI reviewer and a further independent control reviewer.
