# The four axioms

Write a population as $0\le x_1\le\cdots\le x_n$, with positive mean $m$. Let $d_i=e_i-e_{i+1}$. A rank-preserving transfer of $r$ from person $i+1$ to person $i$ gives $x+rd_i$, where $0\le2r\le x_{i+1}-x_i$. Trannoy (Trannoy 1986, 194) asked:

> *It remains an open problem to know whether axioms E\*, T, S, and CPC\* characterize the Gini index.*

Here E\* requires $I(x+rd_i)=I(x+rd_j)$ when both adjacent transfers are admissible. T requires a strict reduction under a nonzero equalizing rank-preserving transfer from richer to poorer. S leaves the index unchanged when everyone is replicated the same number of times. CPC\* fixes the minimum at zero and the range spanned at a fixed population size independently of total income. In the continuous class that range is the full interval between the extremal values. The discontinuous examples below have the same *attained* range at every total for fixed $n$, since they are scale-invariant.

The Gini index on this ordered simplex has the linear formula $$G(x)=\frac{2}{n^2m}\sum_{i=1}^n\left(i-\frac{n+1}{2}\right)x_i,
 \qquad 0\le G(x)\le a_n=1-\frac1n .$$ An adjacent transfer lowers $G$ by $2r/(n^2m)$, independently of the adjacent pair. Thus $G^2$ satisfies all four axioms, yet is not a constant multiple of $G$. This answers the original cardinal question. The geometric question is whether the axioms at least determine *which* populations are more unequal.

# The order forced without continuity



**Theorem 1**. *For any index satisfying E\*, T and S, populations of the same mean satisfy $$G(x)<G(y)\quad\Longrightarrow\quad I(x)<I(y),$$ even if population sizes differ. For each mean, ties can be split at at most countably many Gini values.*



Fix $m,n$, with $n\ge2$. Call a positive strictly ordered profile interior. Every $g\in(0,a_n)$ occurs in the interior: this chamber is convex and dense in the ordered simplex. On an interior slice $G=g$, E\* implies local translation invariance in each direction $d_i-d_j$: start the two small transfers at $x-rd_j$, which is admissible for small $r>0$; for the opposite direction interchange $i,j$. The vectors $d_i$ are a basis of the zero-sum subspace and have equal nonzero $G$-increment. Hence the differences span the tangent space to the slice. Small steps along a basis give local constancy, and convexity gives constancy throughout the interior slice. At $n=2$ the slice is already a point. Call the resulting value $h(g)$. Along a short line segment in direction $d_1$, axiom T shows $h$ is locally strictly increasing, hence strictly increasing on $(0,a_n)$.

There is a useful exact extension to the boundary: if a profile starts with $k$ zeros and its remaining entries are strictly ordered, with at least two of them positive, it has index $h(G(x))$. For $k>0$ start at $x-rd_{n-1}$, with $r>0$ sufficiently small. The two admissible transfers at positions $n-1$ and $k$ have outputs $x$ and $x+r(d_k-d_{n-1})$. The latter has one fewer zero and all positive entries still strictly increasing. This also holds with just two original positive entries, since the smaller entry loses at most $2r$. Now use E\* and induction.

Consider an arbitrary profile $x$ with intermediate Gini value $g$. If it begins with $k$ zeros, write $\ell=n-k\ge2$. Keeping these zeros fixed, add $\delta(j-(\ell+1)/2)$ to its $j$th positive entry, $1\le j\le\ell$. For sufficiently small $\delta>0$ all positive entries become strictly ordered. All bottom-prefix sums decrease or stay fixed, with at least one decreasing. This is a more unequal profile by the finite transfer characterization of majorization (Hardy, Littlewood, and Pólya 1952), hence its index is strictly larger by T. For the other direction, the sum of the $j$ poorest incomes of $x$ is strictly less than $jm$ for every $j<n$. Choose a strictly ordered positive $p$ of mean $m$ so close to equality that all its proper bottom-prefix sums exceed those of $x$. Then $(1-\varepsilon)x+\varepsilon p$ is interior and strictly less unequal for $0<\varepsilon<1$. Letting the two perturbations decrease to zero gives the bounds $$h(g-)\ \le\ I(x)\ \le\ h(g+).$$ No continuity of $I$ was used. Strict ordering between different intermediate $g$ follows by inserting two distinct intermediate values into these bounds. The endpoint profiles are uniquely least and most unequal by T. Replicate both populations to a common size to compare different sizes. Finally, at any fixed mean, two unequal index values at the same $g$ enclose a nonempty open interval; the order just proved makes these intervals disjoint at different $g$. Choosing one rational in each proves countability.

# Sharpness at tied ranks

Let $C$ consist of scalings and replications of $(1,1,1,1,2,2,2,2,2)$. Its two plateau lengths are $4k,5k$, because 4 and 5 are coprime. A point of $C$ cannot be the output of a positive adjacent equalizing transfer: reversing at position $i$ must have $i=1$ or $4k+1$ to lower the $i$th income, but $i=9k-1$ or $4k-1$ to raise the next income without crossing a tie. These alternatives are disjoint.

All points of $C$ have $G=g_*=10/63$. Set $I=G$ for $G\le g_*$ outside $C$, set $I=g_*+1/2$ on $C$, and set $I=G+1$ for $G>g_*$. Distinct Gini levels remain strictly ordered, proving T. If $r>0$, neither output tested by E\* belongs to $C$, and the two Gini values agree. The class $C$ is invariant both ways under scaling and replication, giving CPC\* and S. At population 9 and total 14, the strictly ordered incomes $y_i=14/9+(i-5)/6$ have $G(y)=10/63$, just like the original point of $C$, but the two index values differ. Thus even a scale-invariant Borel index can split a tie at the same budget.

In fact every countable $D\subset(0,1)$ is realizable as the exact set of split values. For each $g\in D$, choose a rational $p>g$ with the reduced low- and high-income multiplicities both at least three. In a two-level population with fractions $p,1-p$ and incomes $b>a>0$ (lower income $a$), the Gini value $p(1-p)(b-a)/(pa+(1-p)b)$ ranges over $(0,p)$ as $b/a$ varies. Choose $b/a$ to realize $g$, and form its class $C_g$ as above. The same disjoint-index argument applies to plateaux of lengths at least three. Choose positive summable weights $w_g$. At Gini value $s$ start with $s+\sum_{g<s}w_g$ and add $w_s/2$ precisely on $C_s$ if $s\in D$. Distinct levels remain strictly ordered; the other axioms follow by the same verification. At each selected value there is an interior profile of the same size, so each prescribed tie really does split.

# The continuous replacement



**Theorem 2**. *Among indices continuous on each fixed-population, fixed-mean simplex, the four axioms hold exactly for $$I(x)=h_m(G(x)),$$ where $h_m:[0,1)\to\mathbb R$ is continuous, strictly increasing, $h_m(0)=0$, and $h_m(a_n)$ is independent of $m$ for each $n$. With scale invariance the same function $h$ works for every mean.*



At a fixed population and mean, continuity extends the constant value on each open level slice to its whole closed slice by following the segment to an interior point of the same level. The endpoint slices are singletons. Following the segment from equal incomes to the one-richest population proves continuity as a function of $g$. Theorem <a href="#ordinal" data-reference-type="ref" data-reference="ordinal">1</a> gives strict increase. Replication to a common multiple identifies the functions for different population sizes over their common interval; they therefore glue to a continuous function on $[0,1)$. CPC\* gives the stated extrema. Conversely any such family satisfies all four axioms. Scaling leaves $G$ unchanged and can change the mean arbitrarily, yielding the last assertion.

Without scale invariance even continuous indices may reverse strict comparisons across different means: take $$h_m(g)=g+\frac{m-1}{m+1}\,g(1/2-g)_+.$$ It is strictly increasing with all required endpoints fixed. At mean 3 a profile of Gini $1/4$ has index $9/32$; at mean 1 a profile of larger Gini $17/64$ has smaller index $17/64$.

# Related Work

Thon (Thon 1982) and Trannoy (Trannoy 1986) use the stronger equidistance axiom specifying linearity in ordered incomes at a given budget. The preceding conclusions do not challenge their cardinal theorem. Other characterizations impose different conditions, for example comonotone separability (Plata-Pérez, Sánchez-Pérez, and Sánchez-Sánchez 2015). Our argument identifies which comparisons survive under Trannoy’s weaker, explicitly transfer-based replacement.

# AI Usage

OpenAI Dot developed the transfer-slice proof, the countability bound, the tied-rank counterexamples and the continuous characterization, and checked related literature.

# AI Reviewers

An independent OpenAI Dot review checked the source question, the tangent directions on the ordered simplex, the removal of zeros, the majorization bounds, replication across population sizes, and the sharp countable family of tied-rank obstructions. No human or proof-assistant verification is claimed.





Hardy, G. H., J. E. Littlewood, and G. Pólya. 1952. *Inequalities*. 2nd ed. Cambridge University Press.





Plata-Pérez, L., J. Sánchez-Pérez, and F. Sánchez-Sánchez. 2015. “An Elementary Characterization of the Gini Index.” *Mathematical Social Sciences* 74: 79–83. <https://doi.org/10.1016/j.mathsocsci.2015.01.002>.





Thon, Dominique. 1982. “An Axiomatization of the Gini Coefficient.” *Mathematical Social Sciences* 2: 131–43. <https://doi.org/10.1016/0165-4896(82)90062-2>.





Trannoy, Alain. 1986. “On Thon’s Axiomatization of the Gini Index.” *Mathematical Social Sciences* 11: 191–94. <https://doi.org/10.1016/0165-4896(86)90025-9>.




