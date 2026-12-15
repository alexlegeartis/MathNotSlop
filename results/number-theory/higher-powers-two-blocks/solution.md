# Higher powers from two blocks of consecutive integers

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

For two disjoint blocks of consecutive positive integers of fixed lengths at least three, we bound the radical of their product strictly above the cube-root threshold by a fixed positive exponent. In particular there are only finitely many perfect powers of exponent at least three, even when the exponent varies. The proof uses the truncated Vojta inequality and compares rational differentials in the boundary case.

## Historical scope

P. Erdős and R. L. Graham, [On products of factorials](https://users.renyi.hu/~p_erdos/1976-25.pdf#page=1), Bull. Inst. Math. Acad. Sinica 4 (1976), 337–355, p. 337, ask when a product of disjoint consecutive blocks can be “a square or higher power”. Their example concerns **squares** for intervals of length at least three; they do not state the exact fixed-two-length higher-power theorem below as a conjecture. We answer the higher-power question for two fixed lengths at least three, allowing an arbitrary exponent at least three. This does not resolve their question for arbitrary numbers of intervals, or Erdős #930 with growing lengths. In particular, squares are kept separate: there are infinitely many disjoint square-product pairs for lengths 3 and 3. For fixed lengths see also M. Bauer and M. A. Bennett, [On a question of Erdős and Graham](https://personal.math.ubc.ca/~bennett/Erdos-Graham.pdf), L'Enseignement Mathématique (2) 53 (2007), 259–264, Theorem 2.1 and discussion on p. 264.

## Result

For positive integers $x,y$ and fixed lengths $k,l\ge3$, put
\[
   P(x,y)=\prod_{i=0}^{k-1}(x+i)\prod_{j=0}^{l-1}(y+j).
\]

**Theorem.** There is $\delta=\delta(k,l)>0$ such that for all sufficiently large $P(x,y)$ with $x+k\le y$ or $y+l\le x$,
\[
 \operatorname{rad}(P(x,y))>P(x,y)^{1/3+\delta}.
\]
Here $\operatorname{rad}(n)=\prod_{p\mid n}p$. Consequently only finitely many such disjoint positive blocks have $P(x,y)=z^e$ with integers $z,e\ge2$ and $e\ge3$, even when e varies with the blocks. In fact the same finiteness holds if every prime occurs to exponent at least three. No numerical cutoff is asserted.

**Input.** The proof invokes [OpenAI, Vojta's conjecture and strong Bombieri–Lang, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L221-L269) (11 December 2026), not independently verified here. In the only case used, K=Q and degree one, it gives
\[
  h_{K_V+D}(p)\le N^{(1)}(D,p)+\epsilon h_A(p)+O(1)
\]
off a proper closed set for V smooth projective and integral, D a reduced geometric normal crossings divisor, A ample, and rational $\epsilon>0$. Each prime outside a fixed bad set contributes $\log p$ at most once, even at crossings.

## 1. A finite set of candidate curves

Write $U=x+k-1$, $V=y+l-1$ and $F_j(T)=\prod_{a=0}^{j-1}(T-a)$, so $P=F_k(U)F_l(V)$. We have
$\log P=k h(U)+l h(V)+O_{k,l}(1)$, for absolute logarithmic height h.

Suppose the theorem fails. Choose a sequence of admissible pairs with $P\to\infty$ and $\limsup\log\operatorname{rad}(P)/\log P\le1/3$. Apply the input on $\mathbf P^1\times\mathbf P^1$ with the vertical and horizontal fibers at each corresponding finite root and infinity. The divisor is geometric simple normal crossings, and the log canonical bidegree is $(k-1,l-1)$. The model given by the same integral equations away from finitely many primes has no contact with infinity for integral U,V; any contact with the roots lies over a prime dividing P. With error height $h(U)+h(V)$ and $\epsilon=1/4$, off the exceptional set
\[
 \log\operatorname{rad}(P)\ \ge\ (k-5/4)h(U)+(l-5/4)h(V)-O(1)
 \ \ge\ (7/12)\log P-O(1),
\]
a contradiction along the sequence. Passing to a subsequence leaves a single geometrically irreducible curve over Q with infinitely many such integral points. Indeed, remove the finitely many isolated, singular and component-intersection points; a geometric component with infinitely many rational points is fixed by Galois.

Siegel's theorem for integral points on this affine curve implies that the smooth projective normalization has genus zero and at most two points at infinity. Equivalently this follows from the input on the normalization with boundary consisting of the poles: after removing finitely many primes, integrality excludes any contact there, while positive log canonical degree would bound height. A smooth rational point gives a parametrization over Q. Write $U=X(t)$, $V=Y(t)$, with degrees $m,n$, zero for a constant, not both zero. Let $s=1$ or 2 be the size of the union of their geometric pole sets.

## 2. A strict divisor inequality except at equal length three

On the parameter line let D be the reduced union of all poles of X and Y and all zeros of $F_k(X)$ and $F_l(Y)$, **without cancelling** zeros against poles of the other factor. Write $d=\#D$ over the algebraic closure. Outside a fixed finite set of primes choose homogeneous coprime presentations for X and Y with no common zeros in each numerator-denominator pair after reduction. A rational t of interest cannot reduce to a pole because X and Y are integral; every other boundary contact gives a prime divisor of P by specialization. The model may use the product of the defining forms with repetitions removed from the geometric support. Thus the count in the input on $\mathbf P^1$ is at most $\log\operatorname{rad}(P)+O(1)$. By height functoriality,
\[
  \log P=(km+ln)h(t)+O(1).
\]
The proper exceptional sets on this line are finite. Applying the input for arbitrarily small rational $\epsilon>0$ gives
\[
 \frac{km+ln}{3}\ \ge\ d-2.
\]

If $m>0$ and $s_X$ is the number of poles of X, total ramification is $2m-2$ by Riemann–Hurwitz, of which $m-s_X$ lies over infinity. Hence the number of distinct points over the k roots is at least $km-(2m-2-(m-s_X))=(k-1)m+2-s_X$. These points are disjoint from X's own poles, so $d-2\ge(k-1)m$ even if there is cancellation in the product. The analogous inequality holds for Y. For a constant coordinate the corresponding right side is zero and that case follows from the nonconstant one. Therefore
\[
 (km+ln)/3\ge d-2\ge M:=\max\{(k-1)m,(l-1)n\}
 \ge(km+ln)/3.
\]
The last step follows from $km\le\frac32(k-1)m\le\frac32 M$ and likewise for $ln$. Equality requires both m,n positive, $k=l=3$ and $m=n$. It also requires that D equal each of the two inverse images of $\{0,1,2,\infty\}$ separately, and that neither map ramify over any other value.

## 3. The equality case

The pole supports and their orders must match. If there are two distinct rational poles in the union, send them to 0 and infinity by a rational change of parameter. Both maps are Laurent polynomials, with at least one having a pole at infinity and at least one at zero. For a map with pole at infinity, clearing denominators in its equation with an integral value gives an integer polynomial in t with fixed nonzero leading coefficient. The rational root theorem bounds the denominator of t. A map with pole at zero similarly bounds that of $1/t$, giving only finitely many rational t. Otherwise there is one pole or a conjugate pair. Since each map is defined over Q and is nonconstant, both have all s poles, each of order $m/s$. A subsequence of real t giving unbounded heights of the integral values approaches a real pole by compactness, ruling out a nonreal conjugate pair. At an approached pole both X and Y tend to positive infinity.

In his work on equal prime supports, [S. Venkat, Proposition D.1](https://hexagonmath.org/pdf/2611.00599v1#page=33) proves that under these pole conditions the joint image of the unramified covers has degree at most two. The degree bound alone does not assert equality of the coordinates; here a direct differential argument uses the positive real branch to obtain that equality.

Write $F(T)=T(T-1)(T-2)$. The differentials
\[
     \omega_X=\frac{dX}{F(X)},\qquad
     \omega_Y=\frac{dY}{F(Y)}
\]
on the parameter line have identical divisors. For either map, each point above a finite root a is a simple pole of the differential, of residue $e_P/F'(a)$ where $e_P$ is the local degree. At a pole of order $m/s$ the differential vanishes to order $2m/s-1$; there are no other zeros because there is no other ramification. Hence $\omega_X=c\omega_Y$ for a nonzero constant c. The sum of the absolute values of all geometric residues for X is
\[
 \sum_{a=0}^2 \sum_{P:X(P)=a}\frac{e_P}{|F'(a)|}
 =m(1/2+1+1/2)=2m,
\]
and likewise for Y. Thus $|c|=1$. In a real local parameter u at the approached pole write $X\sim A u^{-m/s}$, $Y\sim B u^{-m/s}$ for nonzero real A,B. Comparing the differential leading terms gives $c=(B/A)^2>0$. Therefore $c=1$.

On the real half-arc approaching that pole along the chosen subsequence, both values exceed 2. The function $J(b)=\int_\infty^b dT/F(T)$ is well defined and strictly increasing for $b>2$. The derivative of $J(X)-J(Y)$ is zero there; its limit at the pole is zero. Hence $X=Y$ on that arc, which contradicts disjointness for equal lengths. This finishes the theorem.

## Prior art and limits

M. Skałba, [Products of disjoint blocks of consecutive integers which are powers](https://doi.org/10.4064/cm98-1-1), Colloq. Math. 98 (2003), 1–3, allows the number of blocks to vary. The constructions for squares in Bauer–Bennett and related work likewise do not give higher-power finiteness for two fixed lengths. We make no claim about the first discovery of this deduction. The proof places no restriction on the relative order of the two blocks, but requires fixed individual lengths and does not give a threshold as these lengths grow.

## AI usage

OpenAI Dot developed and checked the argument and prepared the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.
