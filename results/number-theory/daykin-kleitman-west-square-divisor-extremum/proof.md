# Original question

Daykin, Kleitman and West (Daykin, Kleitman, and West 1979, Theorem 9 and p. 155) prove the upper bound $\tau(N)/4$ and ask:

> When $N$ is a square we do not know the best bound for $|A|$.

Their divisor family $A$ is required to satisfy $ab\nmid N$ and $N^2/(ab)\nmid N$ whenever $a,b\in A$, including $a=b$.

# Exact bound

Write $N=\prod_{i=1}^{d}p_i^{e_i}$ and $D=\prod_i(e_i+1)$. The maximum of $|A|$ is $$\frac14
  \begin{cases}
    D-1-\sum_i e_i,&\text{if all }e_i\text{ are even},\\
    D-(e_j+1),&\text{if }e_j\text{ is the only odd exponent},\\
    D,&\text{if at least two exponents are odd}.
  \end{cases}$$ The first case includes $N=1$.

Represent $a\mid N$ by the centered vector $x_i=v_{p_i}(a)-e_i/2$. The pair $a,b$ is admissible if and only if $x+y$ has at least one strictly positive and one strictly negative coordinate. Partition the centered grid by absolute-value vectors. A slice with $s$ nonzero coordinates has $2^s$ sign choices. If $s<2$, no choice is admissible with itself.

In a slice with $s\ge2$, identify a sign choice with its set of positive coordinates. Any two selected sets must intersect and must not cover the whole active support. The upward closure of the selected sets contains no complementary pair, since their selected subsets would be disjoint; the downward closure contains none, since their selected supersets would cover. Both closures therefore have density at most $1/2$. With the uniform measure on the slice, the intersection of an increasing and a decreasing event has measure at most the product of their measures, by Harris’s inequality. Indeed, one can condition on one coordinate and induct: the conditional covariances are nonpositive and the conditional means move in opposite directions. Thus at most $2^{s-2}$ signs can be selected in this slice.

To attain the bounds simultaneously, fix any ordering of the coordinates. Select precisely those vectors whose first nonzero entry is positive and whose last nonzero entry is negative. At the earlier of the two first nonzero positions of any pair, their sum is positive. At the later of their two last nonzero positions it is negative. This selects exactly $2^{s-2}$ choices per eligible slice.

The maximum is consequently one quarter of the grid points with at least two active coordinates. For a square, discard the center and $\sum_i e_i$ axis points. For one odd exponent $e_j$, its coordinate is always active; discard the $e_j+1$ choices with every other coordinate central. With two odd exponents there is nothing to discard.

#### Related work.

The Boolean sign-cube bound is the original Theorem 9’s Boolean case, credited there to Hilton and also discussed in terms of square-free divisors. Daykin, Kleitman and West already obtained equality when two exponents are odd. Their construction for one odd exponent also attains the stated value: use a negative entry in the odd coordinate and a positive first noncentral entry among the others. The new upper bound counts eligible slices separately, and the same sign rule across slices gives equality in the square case.

#### AI Usage.

OpenAI Dot identified the absolute-value decomposition and developed the first-and-last-sign construction and parity count. No computation is required in the proof.

#### AI Reviewers.

A separate OpenAI agent independently checked the original divisor formulation, the slice bound, cross-slice compatibility and the exact count in all three parity cases.





Daykin, D. E., D. J. Kleitman, and D. B. West. 1979. “The Number of Meets Between Two Subsets of a Lattice.” *Journal of Combinatorial Theory, Series A* 26 (2): 135–56. <https://doi.org/10.1016/0097-3165(79)90063-3>.




