# q-Difference equations for eventually periodic partition ideals (1972)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

## The original question

[Andrews, Partition Identities (1972), printed p. 47, closing Problem 2](https://georgeandrews1.github.io/pdf/51.pdf#page=38) asks whether the number-of-parts generating function
$$
 F_C(x,q)=\sum_{f\in C}x^{\sum_i f_i}q^{\sum_i if_i}
$$
of a finite-order partition ideal satisfying an eventual two-sided shift condition has a finite homogeneous linear $q$-difference equation with polynomial coefficients. Specifically, there exist integers $r,m$ such that both translates $(f_{i-m})$ and $(f_{i+m})$ lie in $C$ whenever $f\in C$ is supported on indices at least $r$.

A partition is a finitely supported sequence of nonnegative multiplicities. A partition ideal is a lower set for coordinatewise domination. Finite order $k$ means that every nonmember has a nonmember restriction to a contiguous length-$k$ interval, with all entries outside it set to zero.

We prove the intended nonzero-period assertion, with an explicit order bound. The printed wording does not exclude zero period; for that interpretation we also give a counterexample.

## Theorem

Let C be any partition ideal with finite order k, and suppose there are integers r and m≠0 with the eventual two-sided closure in Problem 2. Then there are polynomials $p_0,\dots,p_D\in\mathbb Q[x,q]$, not all zero, such that
$$
 \sum_{j=0}^D p_j(x,q)F_C(xq^{jm},q)=0
$$
after replacing m by its positive absolute value. More precisely, for a finite set of local forbidden patterns as below, let $M\ge1$ be an upper bound on their individual multiplicities. One can take $D\le (M+1)^{k-1}$, so the usual unit-q-shift order is at most $|m|(M+1)^{k-1}$. The generating function is defined coefficientwise in two formal variables; no analytic convergence assumption is needed for this part. The scalar equation is homogeneous.

If m=0 is permitted, the assumption becomes vacuous, and the universal assertion is false already for an order-one ideal. Thus the intended nonzero-period version is affirmative, and the literal zero-period version is negative.

## Proof of the nonzero-period theorem

The empty ideal has F=0 and is trivial. Assume C contains the empty partition. Replace m by $|m|$ and enlarge r so that r≥m+1.

**1. Local membership and eventual periodicity.** For every $j\ge1$ let $D_j\subseteq\mathbb N_0^k$ consist of all vectors $a=(a_0,\dots,a_{k-1})$ such that the partition having these multiplicities in positions j,…,j+k−1, and zero elsewhere, belongs to C. Each $D_j$ is a downset and contains the zero vector. By ideal closure and the order-k condition,
$$
 f\in C\quad\Longleftrightarrow\quad
 (f_j,\dots,f_{j+k-1})\in D_j\text{ for every }j\ge1 .
$$
The forward implication deletes parts outside each window. If f fails membership, Definition 8 provides a window that fails, proving the converse. This uses exactly the original order condition.

For j≥r, every vector in $D_j$ placed at j has no support below r. Its right translate by m belongs to C, so $D_j\subseteq D_{j+m}$. Conversely, every vector in $D_{j+m}$ has its support at or above j+m≥r; the left translation by m belongs to C, with support still positive, hence $D_{j+m}\subseteq D_j$. Therefore
$$
 D_{j+m}=D_j\qquad(j\ge r).
$$
In particular only finitely many distinct local downsets occur, including the finitely many exceptional windows with j<r. No assumption of exact periodicity near the smallest parts is made.

**2. A finite alphabet even when multiplicities are unbounded.** The complement of each $D_j$ is upward closed in $\mathbb N_0^k$. Dickson's lemma says it has finitely many minimal elements, which are forbidden multiplicity vectors. For completeness, an infinite sequence of nonnegative integers has an infinite nondecreasing subsequence (if some value occurs infinitely often, use it; otherwise each bounded set occurs only finitely often and choose successive larger values). Iterating coordinate by coordinate gives an infinite coordinatewise nondecreasing subsequence of any infinite sequence in $\mathbb N_0^k$. Thus there is no infinite antichain of minimal elements. Every point of an upward closed subset dominates a minimal point, by finite descent within the finite box below it. This proves the claimed finite forbidden list; it may be empty.

Since only finitely many $D_j$ occur, choose one $M\ge1$ at least as large as every coordinate of every forbidden vector for every such set. The capped value $\tau(n)=\min(n,M)$ preserves all forbidden-vector containment tests, so
$$
 a\in D_j\quad\Longleftrightarrow\quad
 (\tau(a_0),\dots,\tau(a_{k-1}))\in D_j .
$$
Thus every local test is determined by the finite alphabet $E=\{0,\dots,M\}$, where symbol M covers all actual counts ≥M, not just exactly M. This is the essential distinction from the finite alphabet of actual partitions in the earlier linked/regularly linked partition-ideal theory. In particular unbounded multiplicities can still be constrained by adjacent positions. For example, the order-two ideal $f_i f_{i+1}=0$ allows arbitrary counts at each individual size, but imposes a nontrivial neighboring-support condition.

At position i, the sum of weights of all counts represented by symbol a is the rational function
$$
 w_i(a;x,q)=
 \begin{cases}
 (xq^i)^a,&0\le a<M,\\
 (xq^i)^M/(1-xq^i),&a=M.
 \end{cases}
$$
The last formula sums the geometric series over all actual counts ≥M. There is no truncation of the partition counts.

**3. The finite-state transfer.** Let the state consist of the most recent k−1 capped symbols; there are $d=(M+1)^{k-1}$ possible states, with the single empty state if k=1. Start before position 1 in the all-zero state. On appending a symbol a at position i, move by left-shifting the state and appending a. For i≥k require that the resulting completed length-k window (the previous k−1 symbols followed by a) belong to $D_{i-k+1}$. For i<k there is no completed positive-index window to test. The weight of the transition is $w_i(a;x,q)$. Let $B_i(x,q)$ be the d×d matrix with rows indexed by the old state and columns the new state, summing weights if more than one allowed symbol gives the same transition. Entries are in $\mathbb Q(x,q)$, and their indicated expansions are nonnegative formal series. Each admissible full finite-support multiplicity sequence yields one state path; every legal state path that is eventually all-zero in its appended symbols, with any actual counts in each represented class, yields exactly a partition satisfying all windows. The eventually zero tail must still pass all windows crossing the last positive count; subsequent all-zero windows always pass.

To make this precise without an infinite matrix product, define the d-vector $V_i(x,q)$ whose entry for a specified old state is the sum of weights of all finite-support sequences of actual counts in positions i,i+1,… satisfying every completed-window condition at and after i with that state. It does not test windows already completed before i and charges no weight for the old state. This definition is meaningful even for states that are not reachable from the original start (their entries may vanish). Coefficientwise each fixed q-degree permits nonzero actual counts only at finitely many indices and in finitely many ways, and therefore the sums are well-defined in $\mathbb Q[[x,q]]$. Splitting off the first actual count and grouping it by its capped value proves
$$
 V_i(x,q)=B_i(x,q)V_{i+1}(x,q).
$$
The original function is the entry of $V_1$ for the all-zero start $e_0$:
$$
 F_C(x,q)=e_0^{\mathsf T}V_1(x,q).
$$

Put $t=r+k-1$. For all i≥t the tested window starts at $j=i-k+1\ge r$, so its allowed set is periodic with period m. The entire tail condition, for any fixed entering state, is correspondingly periodic after translating all indices by m. The translation multiplies the weight of each appended part by $q^m$ and never changes any tested capped vector. Thus
$$
 V_{i+m}(x,q)=V_i(xq^m,q),\qquad
 B_{i+m}(x,q)=B_i(xq^m,q)\quad(i\ge t).
$$
Set
$$
 V(x,q)=V_t(x,q),\quad A(x,q)=B_t(x,q)\cdots B_{t+m-1}(x,q),
 \quad P(x,q)=e_0^{\mathsf T}B_1(x,q)\cdots B_{t-1}(x,q)
$$
(with the empty prefix product interpreted as identity). Consequently
$$
 V(x,q)=A(x,q)V(xq^m,q),\qquad F_C(x,q)=P(x,q)V(x,q).
$$
This covers all finite initial restrictions, including windows crossing the prefix/tail boundary. No invertibility of the transfer matrix is assumed.

**4. Scalar elimination without matrix inversion.** Regard the power series as elements of $\mathbb Q((q))[[x]]$, with rational row identities interpreted in $\mathbb Q((q))((x))$; substituting $xq^{-jm}$ for x is well-defined for each finite integer j. Iterating the last vector identity backwards gives, for $j=0,1,\dots,d$,
$$
 F_C(xq^{-jm},q)=R_j(x,q)V(x,q),
$$
where $R_0=P(x,q)$ and for j≥1,
$$
 R_j=P(xq^{-jm},q)A(xq^{-jm},q)
       A(xq^{-(j-1)m},q)\cdots A(xq^{-m},q).
$$
These d+1 row vectors lie in the d-dimensional vector space $\mathbb Q(x,q)^d$, so are linearly dependent over $\mathbb Q(x,q)$. Choose rational coefficients not all zero in such a relation. Clearing denominators, and then substituting $xq^{dm}$ for x, gives a homogeneous scalar q-difference equation with shifts $xq^{(d-j)m}$. Multiplication by a sufficiently large power of q clears all remaining negative q-exponents in its coefficients. The resulting coefficients are in $\mathbb Q[x,q]$ and not all zero, since substitution and clearing nonzero denominators cannot annihilate them simultaneously. This proves the stated bound and theorem. The standard elimination argument is included only for completeness; this is not claimed to be a new elimination theorem.

## The literal zero-shift qualification

If m=0 is allowed, every partition ideal meets the shift premise, with any r. Consider the order-one ideal of all partitions whose part sizes are exactly from $S=\{2^n:n\ge0\}$, with unlimited multiplicities. It is an order-one ideal because any violation is witnessed at a single forbidden size. Its generating series is
$$
 G(x,q)=\prod_{s\in S}(1-xq^s)^{-1}.
$$
Suppose a nontrivial homogeneous linear q-difference equation $\sum_{j=0}^J p_j(x,q)G(xq^j,q)=0$, with polynomial coefficients, existed. Negative shifts can be converted to nonnegative shifts by a finite substitution; assume J is the largest index with nonzero polynomial. If an inhomogeneous polynomial right-hand side is permitted, the same pole argument works. Choose any real $q_0\in(0,1)$ outside the finitely many roots of at least one nonzero coefficient polynomial of $p_J$ as a polynomial in x, so $p_J(x,q_0)$ is not identically zero. Because the product converges absolutely locally near $x=0$, its formal relation specializes there, hence extends meromorphically to all x. Indeed $\sum_{s\in S}q_0^s<\infty$, so the reciprocal product is entire with distinct simple zeros precisely at $x=q_0^{-s}$ and no other zero, and G is meromorphic with simple poles there.

Choose $s=2^n$ so large that no distinct element of S lies within J of s, and $p_J(q_0^{-s-J},q_0)\ne0$; the latter holds for all but finitely many s. Then at $x=q_0^{-s-J}$, the term $G(xq_0^J,q_0)$ has a simple pole, while for each j<J the term $G(xq_0^j,q_0)$ is holomorphic there, since a pole would require $s+J-j\in S$. The nonzero polynomial multiplier cannot cancel this pole, contradiction. Thus the zero-shift reading of the printed problem is false. This example does not have any nonzero eventual period, and does not challenge the intended theorem.

## Related work

Andrews's order-one product theorem and earlier linked-ideal theory ([1974 paper](https://doi.org/10.1090/S0002-9904-1974-13616-5), [1976 book, Chapter 8](https://doi.org/10.1017/CBO9780511608650.011), Theorem 8.11) are classical. Linked ideals require a finite set of actual small-part tails. [Chern–Li (2020)](https://doi.org/10.1016/j.disc.2020.111876) develop this framework, and [Takigiku–Tsuchioka (2019/2020 preprint, published 2024)](https://arxiv.org/abs/1910.12461v2) generalize it to regular forbidden languages over a finite alphabet of actual partitions (Definition 3.8 and Theorems 1.5 and 3.14). These results cover the bounded-multiplicity case, and the general finite-state and elimination machinery is not new.

[Bartholdi (2026), §3.2 and §3.5](https://arxiv.org/html/2611.04020v1), gives a more general holonomic framework for regular partition-boundary languages. Lemma 3.1 treats bounded constrained multiplicities and permits entirely unconstrained colours to remain unbounded. Once such a regular language is available, its normal symbol satisfies a pure $x$-shift equation, and the largest-part marker may be specialized at 1 after removing a common vanishing coefficient factor. The specific issue here is that finite order and eventual translation periodicity do not by themselves bound actual multiplicities. The downset defined by $f_if_{i+1}=0$, for example, permits arbitrary counts at each size but imposes a neighbouring constraint. The Dickson finite forbidden-vector argument supplies the missing finite alphabet for all such ideals; a regular boundary word encoding could then apply Bartholdi's framework, while our rational transfer gives a direct explicit order bound.

No claim is made for the other closing problems of Andrews's 1972 paper, nor for the general characterization of all ideals with $q$-difference equations.

## AI Usage

OpenAI Dot developed the finite forbidden-pattern construction, transfer proof, and zero-shift counterexample.

## AI Reviewers

A separate OpenAI Dot agent independently reviewed the original question, mathematical proof, and relevant literature.
