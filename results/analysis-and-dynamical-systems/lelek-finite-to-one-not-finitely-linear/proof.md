# Proof

# Question and construction

A continuous map $f:[0,1]\to Y$ is finitely linear if some fixed integer
$m$ has the following property: for every $\delta>0$ there is a finite
decomposition of the interval into closed subintervals of length less
than $\delta$ such that each interval's image meets at most $m$ images
of the decomposition. Let $D_f(\delta)$ be the minimum of the maximum
such count; counting the interval's own image changes at most an
additive constant. The question is attributed to Lelek, dated May 15,
1989, in the archived manuscript of the Houston Problem Book [@hpb
Problem 215, p. 397]. It is also catalogued as TBE-OP-3610 [@tbe].

::: theorem
There exists a continuous map from $[0,1]$ onto a compact metrizable
space whose fibers have size at most two, for which
$$D_f(\delta)\asymp\frac{1}{\delta\,[\log(1/\delta)]^2}
\qquad(\delta\downarrow0).$$ More generally, for any function
$h(t)\to\infty$, there is such a map with
$D_f(\delta)\gtrsim1/(\delta h(1/\delta))$ eventually. Every continuous
at-most-$n$-to-one interval map into a metric space has
$D_f(\delta)=o(1/\delta)$.
:::

#### Address permutation.

Choose two copies $C_0,C_1$ of a fat Cantor set in $[0,1/4]$ and
$[3/4,1]$. Starting from these intervals, at depth $d$ retain two end
intervals of length $\ell_d=c2^{-d}(1+2^{-d})$, with $c=1/8$ and depth
zero length $2c$. Each gap is positive, and binary addresses give a
homeomorphism from $\{0,1\}^{\mathbb N}$ onto either set. Equip the
address space with fair Bernoulli probability $\mu$. Choose increasing
positive integers $b_j$ with gaps at least three and $b_j\ge2j+1$;
enumerate their complement by $a_j$ in increasing order. Then $a_j<b_j$.
Let $\pi$ exchange each pair $a_j,b_j$, and write
$B(k)=\#\{j:b_j\le k\}$. Identify each point of $C_0$ with the point of
$C_1$ whose address is permuted by $\pi$, leaving other points
singleton. The relation is closed, being the diagonal together with two
compact graphs of a homeomorphism. Its quotient $Y$ is compact
Hausdorff. It is second countable: for each finite union $O$ of rational
interval opens, use the open set $Y\setminus f([0,1]\setminus O)$, where
$f$ is the quotient map. Every compact fiber lying in an open preimage
admits such a finite union inside that preimage. These sets form a
countable base, so $Y$ is metrizable. The quotient map has fibers of
size at most two.

# Lower bound on intersection counts

Consider any interval partition of mesh less than $\delta<1/2$. Pull
back the portions of its cells on $C_0$ and $C_1$ to address sets
$P_i,Q_j$, with the latter using the permuted coordinate order. Up to
endpoints of measure zero, these are two partitions of the same
probability space. Put $a_i=\mu(P_i)$, $b'_j=\mu(Q_j)$, and
$w_{ij}=\mu(P_i\cap Q_j)$. A lexicographically convex address set is a
disjoint union of maximal prefix cylinders, with at most two per depth:
the parent of a maximal cylinder must straddle one of the two endpoints.
For a cell of mass $a$, this gives
$$\sum_{\text{maximal cylinders }E}\sqrt{\mu(E)}
\le C\sqrt a,\qquad C=\frac{2}{1-2^{-1/2}},$$ by summing the geometric
series starting at the smallest depth present. Each full cylinder
contained in a cell has hull length $\ell_d\ge c2^{-d}$, hence its depth
is at least $L=\lfloor\log_2(c/\delta)\rfloor$.

For a cylinder fixing the first $m$ coordinates and one fixing the
permuted first $n$ coordinates, the normalized intersection measure is
at most $$\frac{\mu(E\cap F)}{\sqrt{\mu(E)\mu(F)}}\le
2^{-|[m]\triangle\pi([n])|/2}.$$ Indeed inconsistent assignments have
zero intersection, and consistent ones fix the union of coordinate sets.
Since each swapped pair contributes at most once in each direction,
$|[m]\cap\pi([n])|\le B(m)+B(n)$. For $m,n\ge L$, the gap condition
gives $B(m)-B(L)\le(m-L)/3+1$, and similarly for $n$. The last displayed
upper bound is therefore at most $4\cdot4^{B(L)}2^{-L}$. Summing
cylinder contributions yields
$$w_{ij}\le4C^2 4^{B(L)}2^{-L}\sqrt{a_i b'_j}.$$ Positive intersections
of addresses imply intersecting images of the corresponding cells. If
their maximum intersection count is $D$, the bipartite graph of positive
$w_{ij}$ has maximum degree at most $D$. Cauchy--Schwarz gives
$$\sum_{w_{ij}>0}\sqrt{a_i b'_j}
\le\sqrt{\sum_{w_{ij}>0}a_i\sum_{w_{ij}>0}b'_j}\le D .$$ Summing
$w_{ij}$, which total $1$, proves $D\ge 2^L/(4C^24^{B(L)})$. This tends
to infinity because $B(L)\le L/3+O(1)$. The argument also works if one
allows arbitrary finite interval covers rather than partitions: greedily
select intervals with successively increasing right endpoints and form a
subordinate partition with at most one new cell per selected interval.
Distinct new cell intersections imply intersections of distinct old cell
images.

# Matching bound and universal limitation

Take $N=\lceil\log_2(4c/\delta)\rceil=L+O(1)$, split at all depth-$N$
hull endpoints on both lobes, and subdivide the complementary gaps to
obtain mesh less than $\delta$. Each cell meets at most two depth-$N$
cylinders, counting hull endpoints, and each cylinder participates in at
most three cells. A fixed prefix matches exactly $2^{N-2B(N)}$ prefixes
in the other order, since $|[N]\cap\pi([N])|=2B(N)$; here $a_j<b_j$. The
only other image intersections come from ordinary shared partition
endpoints. Thus $$D_f(\delta)\le 3+6\cdot2^{N-2B(N)}.$$ Since $N-L$ is
bounded and gaps are at least three, this and the lower bound give
$D_f(\delta)\asymp [\delta4^{B(L)}]^{-1}$. Taking $b_j=2^{j+1}$ gives
the stated logarithmic loss. To realize any divergent $h$, choose the
$b_j$ successively so that $h(t)\ge4^j$ for all $t\ge2^{b_j}/c$; this
yields $4^{B(L)}\le h(1/\delta)$ for all sufficiently small $\delta$.

Finally, let $f$ be any continuous at-most-$n$-to-one map. Fix $\eta>0$.
For every sufficiently short closed subinterval $I$, $f^{-1}(f(I))$ is
contained in at most $n$ intervals of radius $\eta$: otherwise one can
find $n+1$ points pairwise separated by more than $\eta$ in such
preimages for a sequence of intervals of vanishing length. Compactness
gives limits of these separate points and of the shrinking intervals; by
continuity the $n+1$ distinct limit points belong to one fiber. A
uniform partition with cells of length comparable to $\delta$ therefore
has at most $O(n\eta/\delta)+O(n)$ image intersections per cell. Letting
$\eta\downarrow0$ gives $D_f(\delta)=o(1/\delta)$. An injective map
always has bounded degree (only adjacent partition cells meet), so two
is the smallest fiber bound for failure of finite linearity.

#### Scope.

This answers the existence question in ZFC and strengthens it
quantitatively. No formal Lean certification is claimed. The original
finite-linearity notion and earlier work of Lelek [@lelek] are credited.

#### AI Usage.

OpenAI Dot constructed the address-permutation quotient, intersection
estimates and quantitative upper bound.

#### AI Reviewers.

Independent review checked the quotient topology, cylinder bounds, sharp
mesh estimate and primary-source scope.
