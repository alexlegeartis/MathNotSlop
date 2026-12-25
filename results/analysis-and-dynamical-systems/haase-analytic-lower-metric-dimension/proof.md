# The question

For a subset $E$ of a metric space, let $N(E,r)$ be the minimum number of sets of diameter at most $r$ needed to cover $E$, with value $\infty$ when no finite cover exists. Following Haase [Haase, 1988, pp. 15–17, p. 15](https://dml.cz/bitstream/handle/10338.dmlcz/701938/ActaCarolinae_029-1988-2_3.pdf#page=4), write the lower metric dimension as 

$$
d_-(A)=\inf\{\alpha>0:A=\bigcup_n E_n,\ 
 \liminf_{r\downarrow0}N(E_n,r)r^\alpha=0\text{ for each }n\}.
$$

 In Theorem 4(b) on p. 17 he proves that $d_-(A)$ is the supremum of $d_-(K)$ over compact $K\subset A$ when $A$ is analytic and $d_-(A)<\infty$. Immediately afterwards he asks about the remaining case where $A$ need not be a countable union of totally bounded sets. We prove compact regularity directly, without a dimension restriction.

**Theorem 1**. For every nonempty analytic subset $A$ of a complete separable metric space, 

$$
d_-(A)=\sup\{d_-(K):K\subseteq A,\ K\text{ compact}\}.
$$

 If $A$ is not a countable union of totally bounded sets, there is a compact $K\subseteq A$ with $d_-(K)=\infty$.

# A finitely branching compact construction

Fix $0<s<d_-(A)$. Let $\mathcal J$ be the family of sets with $d_-\le s$. This is a sigma-ideal: for each $\alpha>s$, countably many sets in the ideal have countable covers satisfying the defining $\liminf$ condition at exponent $\alpha$, and the countable union of those covers has the same property. Heredity is immediate. It follows that $A\notin\mathcal J$. Represent $A=f(\mathbb N^{\mathbb N})$ by a continuous map from Baire space. For any finite prefix $u$, let $S_u=f([u])$.

For a prefix with $S_u\notin\mathcal J$, remove from $S_u$ the union of its intersections with all members of a countable open basis whose intersections with $S_u$ belong to $\mathcal J$. Write $C_u$ for the remaining set. Thus $C_u\notin\mathcal J$, and every ball about every $x\in C_u$ meets $S_u$ in a set outside $\mathcal J$. In particular the unmodified lower box dimension of $C_u$ exceeds $s$, so for some $\delta_u>0$, 

$$
N(C_u,8\rho)\ge (8\rho)^{-s}\qquad(0<\rho\le\delta_u).
$$

 Indeed if this failed along arbitrarily small scales, then the single set $C_u$ would satisfy the defining lower metric condition at each exponent larger than $s$.

Construct an abstract rooted tree whose vertices are labelled by prefixes $u$ with $S_u\notin\mathcal J$. Descendants extend the ancestor's prefix strictly; siblings need not be disjoint cylinders. Start with the empty prefix and choose $\delta_u\le1$ at the root. At a node $u$ of depth $d$, choose a designated child $v$, with $S_v\notin\mathcal J$ and $\operatorname{diam}S_v\le2^{-d-1}$. To see this is possible, take a sufficiently small ball about a point in $C_u$. Its inverse image in $[u]$ is a countable union of proper prefix cylinders; their images cover a non-$\mathcal J$ subset of $S_u$, so some image is non-$\mathcal J$. Choose $\delta_v<\delta_u/2$ with the preceding covering property for $C_v$.

At each dyadic scale $\rho=2^{-j}\delta_u$ down to the last scale still at least $\delta_v$, choose 

$$
M_\rho=\left\lceil (8\rho)^{-s}\right\rceil
$$

 points of $C_u$ pairwise more than $2\rho$ apart. The greedy construction cannot stop earlier, since that would cover $C_u$ by fewer than $M_\rho$ balls of radius $2\rho$, contradicting the covering bound at $8\rho$. At each selected point choose a proper prefix extension with non-$\mathcal J$ image lying inside its ball of radius $\min(\delta_v/4,2^{-d-2})$, by the same countable inverse-image argument. Use these finitely many prefixes, together with $v$, as the children of $u$. Assign admissible positive $\delta$ values to every child, with $\delta<\delta_u/2$. Continue at every node.

The infinite path space of this finitely branching tree is compact. Each path maps continuously to Baire space by taking the union of its strictly increasing prefixes. The image under $f$ is a nonempty compact set $K\subset A$. For a node $u$, denote by $K_u$ the compact image of paths through that node. Every selected child has an infinite extension and contributes at least one point to $K_u$. In particular for $\delta_v\le r\le\delta_u$ one of the selected scales has $r\le\rho<2r$. Surviving points from that scale are separated by more than $2\rho-\delta_v/2>r$, and therefore 

$$
N(K_u,r)\ge(16r)^{-s}.
$$

 For smaller $r$, follow the designated child chain until the consecutive $\delta$ values bracket $r$. Their geometric decrease ensures such a bracket exists, and their compact sets are contained in $K_u$. Hence the bound holds for every $0<r\le\delta_u$.

# The Baire step

Every nonempty relatively open subset of $K$ contains some $K_u$: choose a path giving one point in the open set and follow it until the diameter of its prefix image is smaller than the radius of a contained neighborhood. If $E\subset K$ has $\liminf_{r\downarrow0}N(E,r)r^\alpha=0$ for $0<\alpha<s$, then its closure in $K$ cannot contain any $K_u$ with relative interior neighborhood as above. Indeed a finite cover of $E$ by sets of diameter at most $r$ also covers its closure after closing each set, without increasing the diameters. Thus $N(\overline E,r)\ge N(K_u,r)\ge(16r)^{-s}$ would contradict the $\liminf$ condition. Every set in such a countable cover is therefore nowhere dense in $K$. Baire's theorem forbids the cover. Hence $d_-(K)\ge s$. Letting $s$ tend to $d_-(A)$ proves the first assertion; the dimension-zero case is immediate from a singleton. Monotonicity supplies the other inequality.

# A single compact set of infinite dimension

If $A$ is not $\sigma$-totally bounded, use instead the sigma-ideal of countable unions of totally bounded sets. The same core $C_u$ lies outside that ideal and is not totally bounded, so $N(C_u,r)=\infty$ for all sufficiently small $r$. At depth $d$ take exponent $s_u=d+1$ in the mesh construction, reducing $\delta_u$ as needed; the required separated families can be chosen at every sampled scale. For a fixed node and a fixed finite exponent $s$, sufficiently deep nodes of the designated chain all satisfy the mesh bound with exponent at least $s$ (take $\delta<1/16$). For all sufficiently small radii the original node inherits these bounds. The Baire argument for every finite $s$ now gives $d_-(K)=\infty$ for the single constructed compact set.

The finite-dimensional result and the definition belong to Haase [Haase, 1988, pp. 15–17](https://dml.cz/bitstream/handle/10338.dmlcz/701938/ActaCarolinae_029-1988-2_3.pdf#page=4); [Haase, 1988](https://doi.org/10.1007/BF01193626). The argument above resolves the explicit non-$\sigma$-totally bounded obstruction and also handles arbitrary infinite-dimensional analytic sets. Later modified lower-box and fractal measure literature is related; the claim here is the stated compact regularity in metric spaces, not a new general theorem about other dimensions. No absolute priority over all subsequent literature is asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the finite-branching compact extraction and Baire argument, inspected the primary source and screened related work.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the source definition, sigma-ideal core, all-scale covering construction and both infinite-dimensional cases. No external or formal verification is claimed.
