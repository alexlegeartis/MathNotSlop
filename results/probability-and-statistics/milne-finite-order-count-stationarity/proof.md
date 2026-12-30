# Finite-order count stationarity without the next order (1971)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

For every positive integer $p$, we construct a multivariate point process on the real line with $2^p$ simple homogeneous Poisson marginals that is stationary to order $p$ but not to order $p+1$ in the sense of Milne (1971). The entire joint count distributions on any $p$ Borel sets, including overlapping sets, coincide with those of a strictly stationary reference process. The construction is an infinitely divisible Poisson cluster process with a compactly supported determinant perturbation of its cluster intensity. A multiplicity variant works with any fixed number of marks.

## Original question

For an $m$-variate point process $N=(N^{(1)},\ldots,N^{(m)})$ on $\mathbb R$, Milne [Milne (1971)](https://openresearch-repository.anu.edu.au/bitstreams/ab090b57-1f72-4b75-bb3c-fa127384be1a/download#page=19), §1.3, p. 8, Eq. (3.5), defines $p$th-order stationarity as invariance of the joint distribution of
$$
  (N(A_1+t),\ldots,N(A_p+t))
$$
under simultaneous translation of arbitrary Borel sets $A_1,\ldots,A_p$. This concerns the full count laws, not just moments, and is not restricted to intervals or disjoint sets. Strict stationarity means $p$th-order stationarity for every $p$. On p. 9 Milne asks
> whether for each $p$ there are $m$-variate point processes which are $p$th order stationary but not strictly stationary or even $(p+1)$th order stationary.
The definitions in §1.2 allow repeated events, even of the same mark. We first give a simple example with finitely many marks, then a variant for any fixed $m$ under the original convention.

**Theorem.**
For every integer $p\ge1$ there is an infinitely divisible, locally finite $2^p$-variate point process $N$ of finite intensity on $\mathbb R$ with homogeneous Poisson marginals and no simultaneous occurrences. Its joint count distributions on any $p$ Borel sets coincide with those of a strictly stationary point process $N_0$, whereas its $(p+1)$-set joint count distributions are not translation invariant.

If multiplicities are permitted, such a separation of consecutive orders is possible with every fixed number $m\ge1$ of marks.


## Construction

Put $k=2^p$, let $J_i=[i,i+1)$ for $0\le i\le k$, and set $I=[0,k+1)$. For $1\le i\le k$, define
$$
  g_i(x)=1_{J_i}(x)-1_{J_0}(x),\qquad \int_{\mathbb R}g_i(x)\,dx=0.
$$
Let
$$
 h(x_1,\ldots,x_k)=\det[g_i(x_j)]_{i,j=1}^k.
$$
Then $h$ is supported on $I^k$, satisfies $|h|\le k!$, and has integral zero by expansion of the determinant. With $D=k+2$ and $\varepsilon=1/(2k!)$, define two intensity densities on $\mathbb R^k$:
$$
 b(x)=1_{\{\max_j x_j-\min_j x_j\le D\}},\qquad
 b_\varepsilon(x)=b(x)+\varepsilon h(x).
$$
Since $b=1$ on $I^k$, the second density is nonnegative, bounded by $3/2$, and supported in the same finite-diameter region. Both measures are $\sigma$-finite. For any bounded Borel set $A$, the intensity of tuples with at least one coordinate in $A$ is at most
$$
  \tfrac32 k|A|(2D)^{k-1},
$$
by integrating with that coordinate as reference. Here $|A|$ denotes Lebesgue measure.

Take Poisson random measures on $\mathbb R^k$ with these densities. Each atom $(x_1,\ldots,x_k)$ contributes one point $x_j$ of mark $j$. Denote the resulting processes by $N_0$ and $N$, respectively. The bound just proved ensures local finiteness and finite intensity. In each bounded tuple box, conditional on the number of atoms, the locations have a joint density. Coordinate coincidences within or between atoms have probability zero. Taking a countable union of boxes proves that the superposition has no simultaneous occurrences.

The coordinate projections of the Poisson random measures are Poisson. Integration of $h$ over all variables except a fixed coordinate gives zero, since there is another column in the determinant and each $g_i$ has integral zero. Thus both processes have the same homogeneous Poisson marginal intensities, obtained by projecting $b$. Simultaneous translation of all coordinates preserves $b$, so $N_0$ is strictly stationary. Splitting each tuple intensity into any prescribed number of equal parts proves infinite divisibility under superposition.

## Cancellation at order $p$

For bounded Borel sets $A_1,\ldots,A_q$ and real variables $0<z_{jr}<1$, write
$$
 v_j(x)=\prod_{r=1}^q z_{jr}^{1_{A_r}(x)}.
$$
Write $G$ and $G_0$ for the joint probability generating functions of the $kq$ counts of $N$ and $N_0$. The Poisson generating formula gives
$$
 \log G=\int_{\mathbb R^k}\left(\prod_{j=1}^k v_j(x_j)-1\right)
 b_\varepsilon(x)\,d^kx,
$$
and the same formula with $b$ gives $\log G_0$. The integrals are finite because only tuples touching the bounded union of the $A_r$ contribute. Since $\int h=0$, determinant expansion and Fubini yield
$$
 \log G-\log G_0=
 \varepsilon\det\left[\int_{\mathbb R}g_i(x)v_j(x)\,dx\right]_{i,j=1}^k.
\tag{1}
$$

Suppose $q=p$. Partition $I$ according to the membership vector
$$
 \beta=(1_{A_1}(x),\ldots,1_{A_p}(x))\in\{0,1\}^p,
$$
and call the resulting cells $C_\beta$ (some may be empty). For each cell define the vector
$$
 c_\beta=\left(\int_{C_\beta}g_i(x)\,dx\right)_{i=1}^k.
$$
There are $k=2^p$ such vectors and their sum is zero. Their span therefore has dimension at most $k-1$. Each $v_j$ is constant on every cell, so each column of the determinant in (1) belongs to this span. The determinant vanishes.

The resulting equality of generating functions on $(0,1)^{kp}$ identifies all coefficients and hence the full joint count laws. In particular these laws are invariant under translation, because $N_0$ is strictly stationary. The argument allows arbitrary overlap among the $A_r$. For unbounded Borel sets, truncate the sets by $[-R,R]$ and translate all the truncations by the same $t$. As $R\to\infty$, monotone convergence of the counting measures gives equality of the count laws even when infinite counts are permitted. Orders below $p$ follow by padding with empty sets.

## Failure at order $p+1$

Choose distinct nonzero binary vectors $\beta_1,\ldots,\beta_k$ of length $p+1$, which is possible because $2^{p+1}-1\ge k$. Reserve the zero vector for $J_0$. For $1\le r\le p+1$, take
$$
 A_r=\bigcup_{i:(\beta_i)_r=1}J_i .
$$
If $w_j(\beta)=\prod_r z_{jr}^{\beta_r}$, the determinant in (1) now has entries $w_j(\beta_i)-1$.

It is a nonzero polynomial in the $k(p+1)$ variables. Indeed, the coefficient of $\prod_{j=1}^k w_j(\beta_j)$ is $+1$: in each column the monomials $w_j(\beta_i)$ are distinct and nonconstant, and their variables belong to that column alone. The target monomial thus comes only from the identity permutation and the nonconstant choice in every factor. The determinant cannot vanish on the entire open cube $(0,1)^{k(p+1)}$.

Choose generating variables for which it does not vanish. Translating all the $A_r$ by any $t>2(k+1)$ makes them disjoint from $I$. Then every $v_j=1$ on $I$, and (1) vanishes. Since the reference process is strictly stationary, the generating functions of $N$ before and after this translation differ. Hence $N$ is not $(p+1)$th-order stationary.

## A fixed number of marks

Use the same tuple intensities, but now let coordinate $j$ contribute $2^{j-1}$ copies of its point to a single counting measure. The resulting two processes are again locally finite, of finite intensity and infinitely divisible. In the generating-function argument, replace $v_j$ by
$$
 v_j(x)=\prod_{r=1}^q z_r^{2^{j-1}1_{A_r}(x)}.
$$
The rank argument at $q=p$ is unchanged. For $q=p+1$, take the same sets and let $w(\beta)=\prod_r z_r^{\beta_r}$. The determinant entries are now $w(\beta_i)^{2^{j-1}}-1$. The monomial
$$
 \prod_{j=1}^k w(\beta_j)^{2^{j-1}}
$$
still has coefficient $+1$. For each variable $z_r$, the binary digits of its exponent identify exactly which columns chose a monomial whose $r$th bit was one. Across all $r$, these digits distinguish the nonzero codes $\beta_i$ and also distinguish a constant choice (all-zero code). Thus only the identity permutation with all nonconstant choices can produce the displayed monomial. The determinant is nonzero, and translation outside $I$ proves failure at order $p+1$ as before.

This gives the result for one mark. For any fixed $m>1$, append $m-1$ independent homogeneous Poisson counting measures to each construction, independent of the first one. Equality of $p$-set laws persists, and the first coordinate alone shows failure at the next order.

The use of multiplicities in this fixed-$m$ variant is essential to obtaining arbitrarily many distinct orders at fixed $m$. In fact, for a simple marked process with $m$ marks, $m$th-order stationarity implies strict stationarity. To see this, regard the process as a simple counting measure on $\mathbb R\times\{1,\ldots,m\}$. Every bounded Borel subset of that space decomposes into at most $m$ mark slices. Its void probability is determined by the joint count law of the corresponding $m$ Borel sets on $\mathbb R$. Invariance of these probabilities implies invariance of the full law by the classical avoidance-functional characterization of simple processes (Mönch and Kallenberg; see [Kallenberg (1973)](https://doi.org/10.1007/BF00736004), [Xia (2007)](https://doi.org/10.1007/s00440-006-0017-2)).

## Relation to earlier work

The first-order case is included for completeness. Milne himself discusses nonsymmetric bivariate intensities in §5.6, p. 87 of [Milne (1971)](https://openresearch-repository.anu.edu.au/bitstreams/ab090b57-1f72-4b75-bb3c-fa127384be1a/download#page=19). Indeed, when $p=1$ the perturbation above is antisymmetric in its two coordinates; the integral over $A\times A$ vanishes for every $A$, but that over $J_1\times J_2$ is nonzero. Milne's subsequent paper [Milne (1974)](https://doi.org/10.2307/1426264) concerns infinitely divisible bivariate Poisson processes. Only its first-page preview was available; we therefore make no priority claim for the bivariate case. Daley [Daley (1971)](https://paperzz.com/doc/7419574/daley–d.j.%3B–1971-some-problems-in-the-theory-of-point-p...), §1, Eq. (1.3), attributes a related scalar first-order question to Lawrance and Cox–Westcott.

The finite-order hierarchy here is stronger than matching ordinary interval counts. Cox and Lewis [Cox and Lewis (1972)](https://doi.org/10.1525/9780520375918-024), pp. 404–405, use interval-based notions of stationarity, whose distinction from the Borel-set definition was emphasized by Milne. Szász Szász (1970) constructed non-Poisson processes with independent Poisson counts on any fixed number of disjoint half-open intervals, as described by Moran [Moran (1976)](https://link.springer.com/content/pdf/10.1007/BF00534778.pdf#page=1), p. 269. Moran extended this approach to disjoint convex Borel sets in the plane.

Xia [Xia (2004)](https://doi.org/10.1007/s00440-003-0314-y), Example 1.1, pp. 468–469, gave point processes with diffuse mean measures and equal one-set count distributions but different two-set laws. His later workshop presentation [Xia (2013)](https://people.smp.uq.edu.au/YoniNazarathy/AUSTNZworkshop/2013/slides/Xia.pdf), slides 11 and 24–27, discusses the numbers of disjoint-set count dimensions needed to determine compound Poisson processes. These identification problems do not assert consecutive-order translation invariance for arbitrary overlapping sets. The determinant cancellation above works with all $2^p$ membership cells created by $p$ arbitrary sets and fails at exactly the next order.

Thus the new scope considered here is the arbitrary-order question for $p\ge2$ in §1.3 of Milne's thesis. We make no separate priority claim for the first-order case, the fixed-mark multiplicity variant, or the classical generating-function and avoidance principles.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope.

## References

- Robin Kingsley Milne, [*Stochastic Analysis of Multivariate Point Processes*](https://openresearch-repository.anu.edu.au/bitstreams/ab090b57-1f72-4b75-bb3c-fa127384be1a/download#page=19), PhD thesis, Australian National University, 1971, DOI [10.25911/5d723c4caa862](https://doi.org/10.25911/5d723c4caa862).
- R. K. Milne, [*Infinitely divisible bivariate Poisson processes*](https://doi.org/10.2307/1426264), Advances in Applied Probability 6(2), 226–227 (1974).
- D. J. Daley, [*Some problems in the theory of point processes*](https://paperzz.com/doc/7419574/daley--d.j.%3B--1971-some-problems-in-the-theory-of-point-p...), Institute of Statistics, UNC Chapel Hill, Mimeo Series 772 (1971).
- D. R. Cox and P. A. W. Lewis, [*Multivariate point processes*](https://doi.org/10.1525/9780520375918-024), Sixth Berkeley Symposium, III, 401–448 (1972).
- Domokos Szász, *Once more on the Poisson process*, Studia Scientiarum Mathematicarum Hungarica 5, 441–444 (1970); see Moran (1976), p. 269.
- P. A. P. Moran, [*Another quasi-Poisson plane point process*](https://doi.org/10.1007/BF00534778), Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete 33, 269–272 (1976).
- Aihua Xia, [*Point processes characterized by their one dimensional distributions*](https://doi.org/10.1007/s00440-003-0314-y), Probability Theory and Related Fields 128, 467–474 (2004).
- Aihua Xia, [*Point processes characterized by their one dimensional distributions*](https://people.smp.uq.edu.au/YoniNazarathy/AUSTNZworkshop/2013/slides/Xia.pdf), workshop presentation (2013).
- Olav Kallenberg, [*Characterization and convergence of random measures and point processes*](https://doi.org/10.1007/BF00736004), Zeitschrift für Wahrscheinlichkeitstheorie und Verwandte Gebiete 27, 9–21 (1973).
- Aihua Xia, [*Acknowledgement of priority concerning “Point processes characterized by their one dimensional distributions”*](https://doi.org/10.1007/s00440-006-0017-2), Probability Theory and Related Fields 138, 323 (2007).
