# Proof

# Result

A set is isosceles-triple-convex if each pair of distinct points belongs to some isosceles triple of distinct points (an equilateral triple is permitted). Let $N(n)$ be the least number of such triples in an $n$-point set with this property, allowing arbitrary Euclidean dimension. Theorem 5.11 of Yuan--Zamfirescu--Zhang [@yzz] gives the lower bound $\lceil n(n-1)/6\rceil$ for odd $n$, and that bound plus one for even $n$. Their final open problem asks whether both bounds are equalities.

::: theorem
For every integer $n\ge3$, $$N(n)=\left\lceil\frac n3\left\lfloor\frac n2\right\rfloor\right\rceil.$$ In fact every minimum triple covering of the pairs of $[n]$ has an exact realization as the isosceles triples of an affinely independent set in $\mathbb R^{n-1}$.
:::

The lower bound holds in every dimension, so the analogous yes/no question for planar sets also has a negative answer for even $n\ge10$.

# Pair coverings and equal-distance edges

The isosceles triples form a covering of all pairs of $[n]$ by three-element subsets. Every vertex participates in at least $\lfloor n/2\rfloor$ triples, since each covers just two of its incident pairs. Counting participations gives $3N\ge n\lfloor n/2\rfloor$. The Fort--Hedlund theorem [@fh] establishes existence of a triple covering $\mathcal H$ of exactly $M=\lceil n\lfloor n/2\rfloor/3\rceil$ triples.

For each pair $e$, let $m_e\ge1$ be the number of covering triples containing it. Form the excess multigraph with multiplicities $m_e-1$. It has total edge count $3M-\binom n2$, and the degree of vertex $i$ is $2r_i-(n-1)$, where $r_i$ is its number of triples. As already described by Fort--Hedlund (Theorems 2--4), the possibilities are: no excess for $n\equiv1,3\pmod6$; a double pair for $n\equiv5$; a perfect matching for $n\equiv0$; a three-edge star and disjoint matching for $n\equiv2,4$. Indeed the degree parity is even for odd $n$, and positive odd for even $n$, so the total excess count ($0,2,n/2,n/2+1$, respectively) forces these forms.

We select two edges from each covering triple so that each selected edge is used only once in the whole covering. In the first three cases each triple contains at most one repeated pair; take any two nonrepeated pairs. In the last case a triple with two repeated pairs must have the star's center $c$ and two of its leaves $a,b,d$; their connecting leaf pair is nonrepeated. Select that pair and assign $ca$ to $cab$, $cb$ to $cbd$, and $cd$ to $cda$ (omit absent triples). The assigned star pairs differ. For all remaining triples choose two nonrepeated pairs. Since a nonrepeated pair belongs to only one triple, these choices never conflict.

# Realization

Partition all pairs into the selected two-edge classes and singleton classes for every unselected pair. Give each class a distinct squared distance in $[1,1+\delta]$, with $0<\delta<1/(n-1)$. Let $D$ be the resulting symmetric hollow matrix and $J=I-\mathbf1\mathbf1^\top/n$. The centered Gram matrix $$G=-\tfrac12 JDJ$$ is positive definite on $\mathbf1^\perp$: the reference matrix with every squared distance one produces $J/2$, and the perturbation has spectral norm at most $(n-1)\delta/2<1/2$ by the maximum absolute row sum bound. Since $G\mathbf1=0$, its rank is $n-1$. The rows of any Gram factor are centered affinely independent points in $\mathbb R^{n-1}$, and the squared distance between rows $i,j$ is $(e_i-e_j)^\top G(e_i-e_j)=D_{ij}$.

Equal distances of different pairs occur exactly in the selected two-edge classes. Each such class consists of incident edges in exactly its assigned triple; there are no other isosceles triples. This realizes $\mathcal H$ as required. The lower and upper bounds agree.

For odd $n$ the formula is the old bound. For even $n$ it is $\lceil n^2/6\rceil$, equal to the old bound for $n=4,6,8$, strictly greater at $n=10$, and strictly greater for every even $n\ge12$ since the two ceiling arguments differ by at least two.

#### Scope and prior.

Fort--Hedlund's combinatorial minimum and repeated-pair description are classical; the contribution is the exact geometric realization via a disjoint equal-edge assignment. The original closing open problem is completely answered in unrestricted dimension. The planar universal-equality assertion fails by the lower bound, but we do not determine the planar minima.

#### AI Usage.

OpenAI Dot derived the pair assignment and near-simplex realization.

#### AI Reviewers.

Independent mathematical and primary-source review verified the covering structures, Gram positivity and precise dimensional scope.
