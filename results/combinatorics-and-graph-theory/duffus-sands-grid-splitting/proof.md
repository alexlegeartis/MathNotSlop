-2.8ex -0.8ex -.2ex 1.45ex .2exThe questions For a maximal antichain $A$
in a finite partially ordered set $P$, assign each marker up or down.
The fraction captured is $|U^\uparrow\cup D^\downarrow|/|P|$, where
$U,D$ are the two marker sets and arrows denote upper and lower
closures. The splitting number $s(A)$ maximizes this fraction over
orientations, $s(P)$ minimizes it over maximal antichains, and $s_k(P)$
restricts the minimization to antichains of size $k$. The class
$\mathcal G_k=\{[k]\times[n]:n\ge k\}$ uses the infimum over grids.
Duffus--Sands [@ds Theorem 1] prove
$$s_k(\mathcal G_k)=1-\frac1k+\frac1{k y_k},\qquad y_k\to\infty.$$
Section 6, Problems 1--4 (pp. 29--31), asks about the even capture
matrix, unrestricted equality, positive exposure of capture vectors, and
their domination by convex combinations. We answer respectively yes, no,
yes, and no. Their separate elementary separation question (Problem 5)
is not counted as a new result.

-2.8ex -0.8ex -.2ex 1.45ex .2exUnrestricted splitting numbers

::: theorem
**Theorem 1**. *For every $k$, $s(\mathcal G_k)\ge1-2/k$. At width
$k=23$ the proposed equality fails. As $k\to\infty$,
$$s(\mathcal G_k)=1-2/k+O(k^{-3/2}).$$*
:::

::: proof
*Proof.* Let $A$ have $m$ markers, ordered by increasing reversed row
rank and increasing column rank. Let $\alpha_i,\beta_i$ count extra rows
and columns in gaps $i=0,\ldots,m$ before, between or after markers.
Maximality is equivalent to $\alpha_i\beta_i=0$ for each $i$: an extra
cell in the same-index open gaps is incomparable to every marker, and
all others are comparable to at least one. Also $\sum\alpha_i=k-m$ and
$\sum\beta_i=n-m$.

For any orientation $o$ the missed-cell count equals $$\begin{aligned}
 E(o)={}&\sum_{[i,j]\text{ all down}}(1+\alpha_{i-1})(1+\beta_j)\\
 &+\sum_{[i,j]\text{ all up}}(1+\beta_{i-1})(1+\alpha_j)-m.
\end{aligned}$$ Here intervals use indices $1\le i\le j\le m$. For a
cell above markers, its full interval of comparable markers is $[i,j]$
exactly when its reversed row is at marker $i$ or in the immediately
preceding row gap and its column is at marker $j$ or the following
column gap. It is missed exactly if all those markers point down. The
other side is dual. Each marker itself contributes to exactly one of the
singleton terms, so subtract $m$; all other cells occur once.

Color gap $i$ with $A$ if $\alpha_i>0$ and $B$ if $\beta_i>0$; choose
either color at empty gaps. At an $A\to B$ transition orient the
intervening marker up; at $B\to A$ orient down. Within each same-color
block of gaps, alternate the internal marker arrows, choosing their
phase by a fair coin. Then no mixed term $\alpha_{i-1}\beta_j$ in the
down sum can be positive, because between those gaps is an up
transition. Similarly no mixed term in the up sum is positive.

The coefficient of $\alpha_a$ is the length of the immediately-left up
run plus the immediately-right down run. Boundary transitions stop these
runs, and internal arrows alternate, so each length is $0$ or $1$ with
expectation at most $1/2$. The coefficient of $\beta_a$ is bounded
similarly. The constant part of $E$ is
$\sum_{\text{runs}}\binom{\text{length}}2$ after subtracting $m$. Each
monochromatic run has length at most three: transitions alternate, and
each internal block can add at most one arrow on either side of a
transition. Therefore the constant part is at most $m$. Altogether,
$\mathbb E E(o)\le m+\sum\alpha+\sum\beta=k+n-m\le 2n$. Some orientation
misses at most $2n$, giving the universal lower bound.

For a strict counterexample take $k=n=23$ and the five markers
$$(17,1),(10,2),(3,3),(2,10),(1,17).$$ Here $\alpha=(6,6,6,0,0,0)$ and
$\beta=(0,0,0,6,6,6)$. Both gaps adjacent to each first two markers have
at least six extra rows, and both gaps adjacent to each last two have at
least six extra columns. Whichever way each of these four markers
points, its singleton contribution contains a linear term at least six.
The constant part and all other terms are nonnegative. Thus every
orientation misses at least 24 cells, and
$s(\mathcal G_{23})\le1-24/529<1-1/23<s_{23}(\mathcal G_{23})$.

More generally take $n=k$, $\ell=\lfloor\sqrt k\rfloor$, $m=2\ell+1$ and
$M=\lfloor(k-m)/(\ell+1)\rfloor$. For sufficiently large $k$, assign $M$
extra rows to each gap $0,\ldots,\ell$ and $M$ extra columns to each gap
$\ell+1,\ldots,2\ell+1$, padding the remainders at the two outer gaps.
This is maximal. Each of the first $\ell$ and last $\ell$ internal
markers contributes at least $M$ to the missed count independent of
orientation. Thus every orientation misses at least
$2\ell M=2k-O(\sqrt k)$. The upper and lower bounds give the asserted
asymptotic. ◻
:::

-2.8ex -0.8ex -.2ex 1.45ex .2exStrict positive exposure and
non-domination For full-width orientations the source capture vector $v$
is given by $v_i=L_i+k+1-R_i$ ($1\le i\le k+1$), where $L_i$ is the last
up marker before $i$ (zero if absent), and $R_i$ the first down marker
at or after $i$ ($k+1$ if absent). This is the source's fully captured
strip count. Maximizing $v\cdot n$ is equivalent to minimizing
$$G(o)=\sum_i n_i+
 \sum_{[i,j]\text{ all up}} n_i+
 \sum_{[i,j]\text{ all down}}n_{j+1}.$$ Indeed $R_i-L_i$ is one plus the
length of the preceding down run and the following up run. The formula
follows by summing these contributions.

Fix any desired orientation $o$ and take $R=2k+1$, $n_1=R^k$ with
$n_{i+1}=Rn_i$ for up markers and $n_{i+1}=n_i/R$ for down markers. All
entries are positive integers. Compare any different orientation,
charging lost interval terms to one flipped index $q$ in that interval.
For $q$ originally up, the total weight of all containing up intervals
is at most $k\sum_{i\le q\text{ in run}}n_i\le2k n_q$. For $q$
originally down it is at most $2k n_{q+1}$. But each such flip gains a
new singleton of weight $Rn_q$ or $Rn_{q+1}$, respectively. All other
new terms are nonnegative and the new singleton terms are distinct. Thus
every other orientation has strictly larger $G$; each capture vector is
uniquely exposed by the explicit positive integer vector $n$.

In particular $v$ cannot be componentwise dominated by a convex
combination of other capture vectors: dotting with its exposing $n$
would give a contradiction. This proves Problems 3 and 4 in full.

-2.8ex -0.8ex -.2ex 1.45ex .2exThe even capture matrix Let $k=2m\ge4$,
index coordinates $x_0,\ldots,x_{2m}$, and subtract $(k-1)J$ from the
source matrix $M_k$, obtaining $C_k$. Put $a=x_0$, $b=x_{2m}$,
$S=\sum_{j=0}^{2m}(-1)^jx_j$. Comparing the two alternating rows
$a^\uparrow,a^\downarrow$ in the table of [@ds Section 3, p. 7] yields
$S=(a+b)/2$; the first row $o_1$ gives $x_1=2a$. For $2\le i<m$, the
listed row $o_i$ has prefix the opposite alternating row, positions
$i-1,i$ equal to $-2,0$, and suffix the alternating baseline row.
Comparing with that baseline yields $$x_i=3x_{i-1}+(-1)^{i+1}
 \left(a+2\sum_{j=1}^{i-2}(-1)^j x_j\right).$$ For $i=2$ this gives
$x_2=5a$, and substitution of the previous equation for $i\ge3$ yields
$x_i=2x_{i-1}+x_{i-2}$. Thus $x_j=P_{j+1}a$ for $0\le j<m$, where
$P_1=1,P_2=2$ and $P_{j+1}=2P_j+P_{j-1}$. Reversed rows give
$x_{2m-j}=P_{j+1}b$. Finally
$$x_m=(-1)^m\left(\tfrac12-\sum_{j=0}^{m-1}(-1)^jP_{j+1}\right)(a+b).$$
The remaining row $oo$ differs from the alternating down row by
$(-2,1,0,\ldots,0,1,-2)$; its equation follows. Hence the space of
vectors whose row products agree is exactly two-dimensional. The source
constructs a nonzero symmetric solution $n_k$ of $M_kx=s_k kJx$, and the
symmetric subspace above has dimension one ($a=b$). This proves
Problem 1. Taking $a=-b$ gives an antisymmetric vector of sum zero with
$C_kx=0$, hence also in the actual kernel of $M_k-s_k kJ$; together with
$n_k$ this proves the full kernel has dimension two. This is only a
linear statement, not a classification of all extremal antichains.

-2.8ex -0.8ex -.2ex 1.45ex .2exScope and checks The primary source
explicitly poses the four questions; the full-width formula and its Pell
construction are prior. A limited priority search found no later answer
to these questions. Exact checks in the accompanying script confirm the
23-grid minimum miss count 24 over all 32 orientations, 1,536 rectangle
identities on smaller antichains, 128 block-phase bounds and 126 strict
exposures. These are diagnostics, not substitutes for the analytic
proofs.

#### AI Usage.

OpenAI Dot developed the proofs and exact diagnostics.

#### AI Reviewers.

Independent mathematical and primary-source review checked all four
questions, the capture matrix table, the orientation argument and exact
diagnostics.
