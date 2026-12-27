# Proof

# Question and theorem

A sequence $x_1,\ldots,x_n$ is convex if $x_i+x_{i+2}\ge2x_{i+1}$.
Latreuch and Belaïdi [@lb §5, p. 26] ask for the convex analogue of the
discrete Grüss bound on the absolute covariance of two bounded
sequences.

::: theorem
If $r\le a_i\le R$ and $s\le b_i\le S$ are convex sequences, then
$$\left|\frac1n\sum_i a_i b_i-
\left(\frac1n\sum_i a_i\right)\left(\frac1n\sum_i b_i\right)\right|
\le C_n(R-r)(S-s).$$ The sharp constants are $C_1=0$, $C_2=1/4$,
$C_3=2/9$. For $n\ge4$ choose $k=1$ for $4\le n\le9$, $k=3$ for $n=10$,
and the nearest integer to $2n/3-3$ for $n\ge11$. Then
$$C_n=\frac{k/3+3/2+1/(6k)}n-\frac{(k+3)^2}{4n^2}.$$ For $n=9$, the
other choices $k=2,3$ yield the same constant. In particular,
$C_n\to1/9$.
:::

The maximizer for $n\ge4$ is obtained by using the same normalized
sequence in both factors: one endpoint has value $1$, followed by zeros,
and the opposite endpoint has a linear increasing hinge of width $k$
from $1/k$ to $1$ (or the reflection of this sequence).

# Reduction to endpoint hinges

Normalize to $[0,1]$ (constant ranges are trivial). Cauchy--Schwarz
bounds absolute covariance by the maximum variance of one convex
sequence; equality is attained by taking two copies of a maximizer.
Subtract its actual minimum, so the sequence $f$ has a zero at some
index $j$ without changing its variance. For $a\ge1$ define
$L_a(i)=(a+1-i)_+/a$ on the index set and $L_0=0$. Let $R_b$ be the
reflected sequence. On the left of $j$ write $t_i=f_i-f_{i+1}$ for
$i<j$, with $t_j=0$. By convexity these numbers are nonnegative and
nonincreasing. The left branch of $f$ equals
$\sum_{i<j}i(t_i-t_{i+1})L_i$. Indeed the consecutive differences agree
by telescoping. The weights sum to $f_1\le1$, so adding the remaining
weight to $L_0$ represents the branch as a convex combination. Reflect
to obtain the right branch's representation. By multiplying the two
probability vectors, $f$ is a convex combination of $L_a+R_b$ with
$a,b\ge0$ and $a+b\le n-1$. Variance is a convex function of a vector,
since it is the squared norm of its centered version divided by $n$.
Thus it suffices to maximize it on these hinge pairs. For $a>0$ the sum
and sum of squares of $L_a$ are
$$S(a)=\frac{a+1}{2},\qquad Q(a)=\frac a3+\frac12+\frac1{6a},$$ and put
$S(0)=Q(0)=0$. The two hinges have disjoint supports, giving
$$V_n(a,b)=\frac{Q(a)+Q(b)}{n}-\frac{(S(a)+S(b))^2}{n^2}.$$ For $a,b>0$
with fixed $a+b$, this is maximized when one is one, because $1/a+1/b$
is convex and maximal at an endpoint of the feasible interval. The
remaining candidate is $V_n(1,b)$.

# Exact optimum

For a single nonzero hinge, completing the square gives
$$n^2 V_n(a,0)=\frac{n^2}{9}+\frac n6+\frac{n}{6a}
-\frac{(a+1-2n/3)^2}{4}\le\frac{n^2}{9}+\frac n3.$$ For two hinges with
one of width one, $$n^2 V_n(1,b)=\frac{n^2}{9}+\frac n2+\frac n{6b}
-\frac{(b-u)^2}{4},\qquad u=2n/3-3.$$ For $n\ge6$ choose a nearest
integer to $u$ in $[1,n-2]$. It gives at least $n^2/9+n/2-1/16$,
strictly greater than the single-hinge bound. The cases $n\le5$ follow
directly from the finite list of pairs. Let $F(b)=n/(6b)-(b-u)^2/4$. Its
forward difference is
$$D(b)=F(b+1)-F(b)=\frac n3-\frac b2-\frac74-\frac{n}{6b(b+1)} .$$ It
satisfies $D(1)=(n-9)/4$ and $D(b+1)-D(b)=-1/2+n/[3b(b+1)(b+2)]$,
strictly decreasing in $b$. For $n\le8$ all differences are negative; at
$n=9$, $D(1)=D(2)=0$ and later differences are negative. For $n>9$ the
positive initial difference and strict discrete concavity imply a single
transition to negative differences. At $n=10$, $D(2)>0>D(3)$. For
$n\ge11$, let $k$ be the nearest integer to $u$. Then $D(k)<0$ directly.
To verify $D(k-1)>0$, distinguish the residues $n=3m,3m+1,3m+2$: the
initial part $n/3-(k-1)/2-7/4$ is respectively $1/4,1/12,5/12$, while
the positive product $(k-1)k$ exceeds respectively $2m,6m+2,2(3m+2)/5$.
These elementary inequalities follow by substituting the corresponding
$k=2m-3,2m-2,2m-2$ and checking $m\ge4,4,3$ respectively. Thus $k$ is
the unique maximum for $n\ge11$. The theorem follows. Direct exact substitution also verifies the formula against all hinge-pair values for $2\le n\le120$.

#### Related work and scope.

The classical Biernacki--Pidek--Ryll-Nardjewski inequality for
unrestricted bounded sequences is recalled immediately before the
original question. The convexity method and hinge generators have
earlier precedents, including Móri [@mori] and Csiszár--Móri [@cm], who
consider continuous integral inequalities under different
normalizations. Here the constant is exact at every discrete length,
with only bounded ranges and convexity imposed.

#### AI Usage.

OpenAI Dot found the hinge representation and the exact finite-length
optimization.

#### AI Reviewers.

Independent mathematical and primary-source review checked the
reduction, integer optimization and exact arithmetic diagnostics.
