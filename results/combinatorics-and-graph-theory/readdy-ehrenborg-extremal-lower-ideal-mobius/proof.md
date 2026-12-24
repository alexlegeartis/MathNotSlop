# Proof

# Rank-profile principle

Let $P$ be a bounded finite graded poset of rank $R$, with
$\hat0,\hat1$, and let $I$ be a nonempty proper lower ideal. Write
$\mu(I)$ for the Möbius number of $I$ with the top adjoined.
Readdy [@readdy §4, p. 121] conjectured that an optimal lower ideal can
be rank-selected for Eulerian posets with adjacent ranks biregular and
unimodal rank sizes.

::: theorem
Suppose $\mu_P(\hat0,x)=(-1)^i w(x)$ at rank $i$, with nonnegative
weights and strictly positive rank totals $W_i$. Suppose each pair of
consecutive ranks admits a coupling of the weighted probability
distributions $w/W_i$ supported on cover relations. Among nonempty
proper lower ideals the maximum of $|\mu(I)|$ equals
$$\max_{0\le k<R}|S_k|,\qquad S_k=\sum_{i=0}^k(-1)^iW_i .$$ It is
attained by a rank prefix. In particular this holds for the Eulerian
biregular class of Readdy, without assuming unimodality.
:::

::: proof
*Proof.* Let $\alpha_i=W_i^{-1}\sum_{x\in I\cap P_i}w(x)$. If the upper
endpoint of a coupled edge belongs to $I$, its lower endpoint does as
well, so $1=\alpha_0\ge\alpha_1\ge\cdots\ge\alpha_{R-1}\ge\alpha_R=0$.
The Möbius recursion within $I$ is unchanged at each of its elements.
Setting $\gamma_k=\alpha_k-\alpha_{k+1}$, we obtain
$$\mu(I)=-\sum_{i=0}^{R-1}(-1)^iW_i\alpha_i
=-\sum_{k=0}^{R-1}\gamma_k S_k .$$ The coefficients are nonnegative and
sum to one, so the absolute value cannot exceed $\max_k|S_k|$. A prefix
realizes the corresponding term exactly. In the Eulerian case $w(x)=1$,
and the uniform distribution on edges of a biregular bipartite cover
graph has uniform marginals. ◻
:::

Equality holds precisely when the positive $\gamma_k$ are supported on
indices with the same extremal value $S_k=\sigma\max|S|$, for a single
sign $\sigma$. This condition need not force a prefix in general. As an
example take two copies of the rank-five butterfly poset, identifying
their bottom and top (two elements at each of the four interior ranks in
each copy, with all adjacent cross-level edges within each copy). All
proper intervals are Eulerian, and the full rank sequence $1,4,4,4,4,1$
has alternating sum zero, proving the full interval is Eulerian as well.
The rank sizes are unimodal and adjacent covers biregular. Its
proper-prefix sums are $1,-3,1,-3,1$. The ideal containing the bottom,
both copies' rank-one elements, and just one copy's rank-two and
rank-three elements maximizes $|\mu|=3$ without being a prefix. Thus the
existence interpretation of the 1992 conjecture is true, whereas a
universal assertion about all maximizers is false.

# The r-cubical lattice

In their 1995 conference article [@er §6, p. 179], Ehrenborg and Readdy
suggest that among nonempty lower rank prefixes of the $r$-cubical
lattice of rank $n+1$, $\lceil (r-1)n/(2r-1)\rceil$ is the unique
maximizing cutoff. They also ask if the same result holds for arbitrary
lower ideals. The $r=2$ result is credited in their text to Readdy's
earlier work.

::: theorem
For integers $r\ge2$, $n\ge1$, the unique maximizing nonempty rank
prefix $[1,k]$ is $$k_*=\left\lceil\frac{(r-1)n}{2r-1}\right\rceil.$$ It
gives the maximum over arbitrary nonempty proper lower ideals. The
maximizing ideal is unique except that, when $n=1$ and $r=2$, the ideal
consisting only of the bottom and the ideal including both atoms both
attain the same absolute value.
:::

::: proof
*Proof.* Represent the lattice by strings of $n$ symbols, each either
one of $r$ colors or a star above all colors, with an added bottom. A
string with $i$ stars has rank $i+1$. Let $q=r-1$. The Möbius value from
the bottom to such a string is $(-1)^{i+1}q^i$: the inductive summation
over its lower interval is $1-(r-q)^i=0$, including the claimed final
term. Thus $W_0=1$ and $W_{i+1}=a_i=\binom ni r^{n-i}q^i$ for
$0\le i<n$. Uniform edge coupling applies since these weights are
constant on ranks and the adjacent cover graphs are biregular. Set
$b_k=(-1)^k S_k$ for $0\le k\le n$. Recursion gives $b_0=1$ and
$b_{k+1}=a_k-b_k$. The generating polynomial is
$$\sum_{k=0}^n b_k z^k=\frac{1+z(r+qz)^n}{1+z}
=1+qz\sum_{j=0}^{n-1}(r+qz)^j,$$ using $r-q=1$. In particular all $b_k$
are positive, so they give absolute values of the prefix numbers. For
$1\le k<n$ coefficient expansion gives
$$b_{k+1}-b_k=q^k\sum_{j=k-1}^{n-1}
 \binom{j}{k-1}r^{j-k}
 \left[\frac{q(j+1)}k-(r+q)\right].$$ Let $J$ have probabilities
proportional to $r^j\binom{j}{k-1}$ over the indicated range and put
$D=n-1-J$. The weights of $D$ have consecutive ratios at most $1/r$.
Comparing the tail weights to their shifted predecessors shows
$\mathbb P(D\ge t)\le r^{-t}$ for every integer $t\ge1$. Since the
support is finite, $\mathbb E D<1/(r-1)=1/q$, and $\mathbb E D>0$ when
$k<n$. The difference has the sign of $nq-(r+q)k-q\mathbb E D$. The
integer $nq-(r+q)k$ is either at least one, giving a positive
difference, or nonpositive, giving a negative difference. Thus the
sequence $b_1,\ldots,b_n$ strictly increases up to the stated ceiling
cutoff and strictly decreases thereafter. Moreover $b_1=r^n-1>b_0$
except for the stated degenerate pair. The rank-profile theorem proves
optimality over arbitrary ideals; its equality characterization forces
the unique maximizing prefix whenever the maximal $b_k$ is unique. In
the degenerate pair the two signed prefix sums have opposite signs and
the same absolute value, giving exactly the two stated ideals. This
proves both 1995 assertions. ◻
:::

The companion integer verifier independently checks all cutoffs for
$2\le r\le30$, $1\le n\le100$. The proof is analytical and does not
depend on these checks.

#### Scope and related work.

The normalized matching principle is a standard rank method. The two
conference questions of 1995, which are distinct from the
all-rank-selection ab-index theorem, are absent from the final 1996
article. The special cubical case is known, and the unrestricted 1995
classification question of all posets is not claimed here. The 1992
existence question and two 1995 lower-ideal assertions are covered by
the same mechanism.

#### AI Usage.

OpenAI Dot developed the weighted-prefix proof and exact cutoff
argument.

#### AI Reviewers.

Independent mathematical and primary-source review checked the
recurrence, tail comparison and exact integer verification.
