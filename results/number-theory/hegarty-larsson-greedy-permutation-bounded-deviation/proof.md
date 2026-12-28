# Bounded deviations of periodic-domain greedy permutations (2006)

Alexey Kravatskiy · 28 December 2026

Research led by OpenAI Dot

## Abstract

We prove Conjecture 6.4 of Hegarty and Larsson (2006). For every choice of the positive integral parameters $m,p,k$, the associated greedy permutation remains at bounded distance from its two asymptotic lines. The proof strengthens the original asymptotic argument by showing that both types of constrained indices have bounded gaps and then establishing a contracting recurrence for the counting discrepancy.



## The question

Fix positive integers $m,p,k$. Let $S=k\mathbb N$, where $\mathbb N=\{1,2,\ldots\}$, and let $M$ be the multiset containing $p$ copies of every integer multiple of $m$, including zero and negative multiples. The greedy rule constructs $\pi(n)$ in increasing order of $n$: it is the least positive integer not already used as an image, with the additional restriction, when $n\in S$, that the displacement $\pi(n)-n$ be an unused copy from $M$. Hegarty and Larsson [1], p. 24, Conjecture 6.4, ask whether there exists a positive integer $c_{m,p,k}$ such that, for every $n\in\mathbb N$, $\pi(n)$
> differs from one of the numbers $\lfloor nL\rfloor$ and $\lfloor nl\rfloor$ by at most $c_{m,p,k}$.

Here $L,l$ are the asymptotic slopes from their Theorem 3.3, equations (6) and (7).

Put $h=m/p$ and $\delta=1/k$, and let $\alpha$ be the unique positive root of

$$
\tag{1}
 h\alpha^2+(1+\delta-h\delta)\alpha-\delta=0.
$$

The polynomial is negative at zero and positive at $\delta$, so $0<\alpha<\delta$. Substitution of $r=s=p/m$ and $\delta=1/k$ into the fixed point of [1], Lemma 3.2 and Theorem 3.3, gives (1), with
$$
 L=1+h\alpha,\qquad l=1-h\delta+h\alpha.
$$
We will use the consequences

$$
\tag{2}
 \alpha\delta=L(\delta-\alpha),\qquad
 l=\frac{(1-\alpha)L}{L-\alpha}>0 .
$$


Write $d(n)=\pi(n)-n$ and partition the index set into
$$
 A=\{n\in S:d(n)\ge0\},\quad
 B=\{n\in S:d(n)<0\},\quad C=\mathbb N\setminus S.
$$
Let $D=B\cup C$.

**Theorem.** There is a constant depending only on $m,p,k$ such that
$$
 \pi(n)=
 \begin{cases}
 Ln+O(1),&n\in A,\\
 ln+O(1),&n\in D.
 \end{cases}
$$
In particular Conjecture 6.4 holds for all the original parameters.



## Uniform bounds on the index gaps

Proposition 3.1 of [1] proves that $\pi$ is a permutation of $\mathbb N$ and establishes three properties, denoted there by U, U1 and U2. At every constrained index the displacement is either the smallest available nonnegative displacement or the largest available nonpositive displacement (U); the displacement is nondecreasing on $A$ and nonincreasing on $B$ (U1); the image $\pi$ is strictly increasing on each of $A$ and $D$ (U2).

Let $F(t)=\#(A\cap[1,t])$ and $G(t)=\#(B\cap[1,t])=\lfloor t/k\rfloor-F(t)$ for nonnegative integers $t$. By U, the $j$th index in $A$ has displacement $m\lfloor (j-1)/p\rfloor$, and the $j$th index in $B$ has displacement $-m\lceil j/p\rceil$. Consequently

$$
\tag{3}
 d(a)=hF(a)+O(1),\qquad d(b)=-hG(b)+O(1)
 \quad(a\in A,\ b\in B).
$$

All $O(1)$ terms in what follows are bounded by constants depending only on the fixed parameters.

First consider an interval of consecutive indices containing no $A$. All of its indices belong to $D$, so strict increase of the integer images implies that $d$ is nondecreasing on this interval. On its $B$ indices, however, $d$ is also nonincreasing by U1. These displacements are therefore equal, and at most $p$ indices can have this negative displacement. Since all multiples of $k$ in the interval belong to $B$, its length is at most $k(p+1)$. This proves that $A$ is infinite and has bounded gaps.

Furthermore, for every interval $I$ of $T$ consecutive integers,

$$
\tag{4}
 \#(\pi(A)\cap I)\le\frac{T}{k+h}+O(1).
$$

Indeed, if it contains $q\ge1$ images of $A$, the corresponding first and last indices differ by at least $k(q-1)$, while their displacements differ by $h(q-1)+O(1)$ by (3). Thus the difference of the extreme images is at least $(k+h)(q-1)-O(1)$.

We now prove bounded gaps in $B$. Suppose $b\in B$ and $(b,n]$ contains no index in $B$. Write $H=n-b$. Let $c$ be the largest index in $C\cap(b,n]$, if this set is nonempty, and $c=b$ otherwise. By U2 the largest image of a $D$ index at most $n$ is $\pi(c)$. Set $\Delta=\pi(c)-\pi(b)\ge0$. Since $\pi$ is a permutation and is strictly increasing on $D$, the $D$ images in $(\pi(b),\pi(c)]$ are precisely the images of $C\cap(b,c]$. Hence (4) implies
$$
 \Delta \le (1-\delta)H+\frac{\Delta}{k+h}+O(1).
$$
In particular,

$$
\tag{5}
 \Delta\le\gamma H+O(1),\qquad
 \gamma=\frac{1-\delta}{1-1/(k+h)}<1.
$$

The inequality is valid also for $k=1$, when $\gamma=0$.

For all sufficiently large $b$, the $p$ copies of zero have been used: $A$ is infinite and U exhausts these copies at the first $p$ indices of $A$. Until the next $B$ occurs, the largest available negative displacement $d_*$ is fixed and differs from $d(b)$ by at most $m$. For a constrained index $x\in(b,n]$ with $x+d_*>\pi(c)$, the positive integer $x+d_*$ would satisfy the displacement constraint and is smaller than the chosen $\pi(x)$, since $x\in A$. By the greedy rule it must already have been used. Its preimage cannot belong to $D$, since every earlier $D$ image is at most $\pi(c)$. Therefore $x+d_*\in\pi(A)$.

Such $x$ are all multiples of $k$ in a terminal subinterval of $(b,n]$ of length at least $H-\Delta-m-O(1)$, because
$$
 \pi(c)-d_*=b+\Delta+d(b)-d_*\le b+\Delta+m .
$$
By (5) this length is at least $(1-\gamma)H-O(1)$. Translating that interval by $d_*$, we obtain an interval of length $T\ge(1-\gamma)H-O(1)$ containing at least $T/k-O(1)$ images of $A$. Together with (4) and $1/k>1/(k+h)$, this bounds $T$ and hence $H$ uniformly.

If $B$ were empty, or had a last element, apply the same argument to the tail following a fixed index $b$ after exhaustion of the zero displacements, with $\pi(b)$ replaced by the largest earlier $D$ image (zero if there is none). The count for $\Delta$ is unchanged, since subsequent $D$ indices are all in $C$. The difference between the baseline image and $b+d_*$ is now merely a fixed constant. The same terminal-interval argument would bound every length of the $B$-free tail, a contradiction. Thus $B$ is infinite, and its gaps are bounded, including the finite beginning.

For any sufficiently large $n\in D$, the preceding and following $B$ indices lie within bounded distance of $n$. By U2 they bracket $\pi(n)$ between their respective images. Using (3) and the fact that $F$ changes by at most the index increment, we conclude that

$$
\pi(n)=n+hF(n)+O(1) \qquad(n\in A),\tag{6}
$$

$$
\pi(n)=(1-h\delta)n+hF(n)+O(1) \qquad(n\in D).\tag{7}
$$

Finitely many small indices may be absorbed into the bounds. These formulas and the bounded index gaps imply that successive images in $\pi(A)$ and in $\pi(D)$, respectively, also have bounded gaps.

## A contracting discrepancy recurrence

The aim is now to prove $F(t)=\alpha t+O(1)$. For sufficiently large $a\in A$, define
$$
 b=b(a)=\max\{j\in D:\pi(j)\le\pi(a)\}.
$$
The bounded gaps in the increasing sequence of $D$ images give $\pi(b)=\pi(a)+O(1)$. By U2 and bijectivity, the integers at most $\pi(a)$ comprise exactly the $F(a)$ images of $A$ indices at most $a$ and the $b-F(b)$ images of $D$ indices at most $b$. Thus $\pi(a)=F(a)+b-F(b)$. Equations (6) and (7) give

$$
\begin{aligned}
b-F(b)&=a+(h-1)F(a)+O(1),\\
 (1-h\delta)b+hF(b)&=a+hF(a)+O(1).
\end{aligned}
$$

Writing $Q=1+h-h\delta>0$ and eliminating $F(b)$, we get

$$
\tag{8}
 Qb=(1+h)a+h^2F(a)+O(1).
$$


Let $E(t)=F(t)-\alpha t$ be the counting discrepancy. By (1),
$$
 (1-\alpha)(1+h+h^2\alpha)=Q[1+(h-1)\alpha].
$$
Substitution into (8) and the first preceding identity cancels the linear term in $a$, yielding

$$
\tag{9}
 E(b)=\lambda E(a)+O(1),\qquad
 \lambda=\frac{(1-\alpha)h^2}{Q}-(h-1)=1-\frac{hl}{Q}.
$$

We have $Q=h(1-\alpha)+l$, and by (2),
$$
 Q-hl=h(1-\alpha)-(h-1)l
       =\frac{1-\alpha}{L-\alpha}>0.
$$
Therefore $0<\lambda<1$.

It remains to pass from the indices $b(a)$ to every integer. The sequence $b(a)$, as $a$ increases through $A$, is nondecreasing and unbounded. It has bounded jumps, because successive $A$ images are at bounded distance, and the intervening $D$ images correspond to $D$ indices with bounded gaps. Moreover $b(a)>a$ for all sufficiently large $a$: the bounded gaps of $A$ imply $F(a)$ grows without bound, so $\pi(a)-a\to\infty$ by (6). There is a $D$ index $j>a$ within bounded distance of $a$, and $\pi(j)\le j$ (by the negative displacement on $B$, and by the unrestricted least-unused-integer rule on $C$). For large $a$ this gives $\pi(j)<\pi(a)$, so $b(a)\ge j>a$.

For every sufficiently large integer $t$, choose $a\in A$ with $b(a)\le t$ and $t-b(a)=O(1)$, using the bounded jumps. Then $a<t$. Since $F$ changes by at most the index increment, $E(t)-E(b(a))=O(1)$. Equation (9) therefore gives
$$
 |E(t)|\le\lambda|E(a)|+K,\qquad a<t,
$$
with a fixed constant $K$. Strong induction, using a bound at least $K/(1-\lambda)$ and at least all the finitely many initial values of $|E|$, proves $E(t)=O(1)$. Substituting into (6) and (7) proves the theorem. Passing to integer parts of the two slopes changes the estimates by at most one.

## Related Work

Hegarty and Larsson's Theorem 3.3 already proves the asymptotic slopes by means of gap-density estimates and an asymptotic recurrence (Claims 1 and 2, equations (10)–(12)). The contribution above is the uniform bounded-gap estimates, the bounded-error version of that recurrence, and the strong induction that eliminates cumulative errors. The same paper proves the special case $(m,p,k)=(1,1,2)$ in Theorem 6.1.

The case $k=1$ is the complementary-pair problem in Conjecture 5.1. Larsson [2], p. 679, reports general bounds for this case due to Hadad, and Fraenkel and Peled [3], Section 2 and Theorem 4.3, treat the corresponding approximately linear complementary pairs. We do not claim a new solution of $k=1$. Xu [4], Section 1, distinguishes the prescribed-multiplicity problem of Hegarty and Larsson from a position-dependent, bounded symmetric-exclusion recurrence; the latter is an involution framework, not the general periodic-domain conjecture here.

## AI Usage
OpenAI Dot developed the argument and prepared the note.

## AI Reviewers
A separate OpenAI Dot agent independently reviewed the mathematical proof, the original question and the related literature. The review found no mathematical or statement defect and identified the special-case priority discussed above. No human or Lean verification is claimed.


## References

1. Peter Hegarty and Urban Larsson. *Permutations of the Natural Numbers with Prescribed Difference Multisets*. Integers 6 (2006), A03. [Full text](https://math.colgate.edu/~integers/g3/g3.pdf).
2. Urban Larsson. *2-Pile Nim with a Restricted Number of Move-Size Imitations*. Integers 9 (2009), 671–690. [DOI](https://doi.org/10.1515/INTEG.2009.053), [full text](https://math.colgate.edu/~integers/jg4/jg4.pdf).
3. Aviezri S. Fraenkel and Udi Peled. *Harnessing the Unwieldy MEX Function*. Games of No Chance 4 (2015), 77–94. [DOI](https://doi.org/10.1017/9780511820809.008), [full text](https://library.slmath.org/books/Book63/files/131104-Fraenkel-2.pdf).
4. Jin Xu. *Sharp Periodic Window Bounds for Symmetric mex Sequences and an Application to Gale's Nim*. Preprint (2026). [Zenodo manuscript](https://zenodo.org/records/24785793/files/gales-nim-R502-v7.1.pdf).
