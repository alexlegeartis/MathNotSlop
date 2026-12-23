# The question and a counterexample

A product $\prod_i X_i$ has *FUPCON* if whenever a subcontinuum $M$ projects onto every factor, each open set $O\supset M$ contains a connected open $V$ with $M\subseteq V\subseteq O$. Here and below a solenoid is the inverse limit of circles under covering maps given by powers of degree greater than one.

> Do full projections imply arbitrarily small connected open neighborhoods for *“the product of two non-homeomorphic solenoid groups”*? *Bellamy and Łysko (2014), §6, question (4), p. 230 (Bellamy and Łysko 2014).*

The answer is no. In multiplicative circle coordinates, indexed from zero, the map $$f:\Sigma_6\longrightarrow\Sigma_2,\qquad
 f(x)_n=x_n^{3^n},$$ is a continuous homomorphism: $f(x)_{n+1}^2=x_{n+1}^{6\cdot3^n}=f(x)_n$. It is onto, since its image contains the dense one-parameter subgroup with coordinates $\exp(2\pi it/2^n)$; use $x_n=\exp(2\pi it/6^n)$. The solenoids are not homeomorphic: their first Čech cohomology groups, the direct limits under multiplication by the degrees, are $\mathbb Z[1/6]$ and $\mathbb Z[1/2]$, and only the former is divisible by three.

The graph of $f$ has full projections. The shear $(x,y)\mapsto(x,yf(x)^{-1})$ sends it onto $\Sigma_6\times\{1\}$. A small chart $U$ around $1$ in $\Sigma_2$ is the product of an open interval and a Cantor set. If there were a connected open neighborhood of the horizontal slice inside $\Sigma_6\times U$, its second projection would be nonempty, connected, and open in $U$, an impossibility.

# The classification

Each solenoid $S_i$ has a prime presentation: refine the power maps by factoring their degrees. Denote the resulting infinite sequence of primes by $P_i=(p_{i,1},p_{i,2},\ldots)$.



**Theorem 1**. *The product $\prod_{i\in I}S_i$ has FUPCON if and only if, for every pair $i\ne j$, one can remove finite prefixes of $P_i$ and $P_j$ so that their remaining sets of primes are disjoint. For stationary integer degrees this means precisely that the degrees are pairwise coprime.*



#### The obstruction from a common quotient.

Put $d_{i,0}=1,\ d_{i,k}=\prod_{\ell=1}^kp_{i,\ell}$, and $A_i=\bigcup_k d_{i,k}^{-1}\mathbb Z\subseteq\mathbb Q$. A point of $S_i$ is equivalently a homomorphism $A_i\to\mathbb R/\mathbb Z$, evaluated on the generators $1/d_{i,k}$, with the topology of pointwise convergence. For $B=A_i\cap A_j$, the maximum denominator exponent at each prime is the minimum of the two exponents, allowing infinity. Thus $B$ is cyclic precisely when the prime tails can be made disjoint: there may only be finitely many shared primes, each occurring finitely often on at least one side. Remove those finite occurrences by deleting prefixes.

If $B$ is noncyclic, its circle-valued character space $S$ is a solenoid: exhaust $B$ by $b_k^{-1}\mathbb Z$ with strictly increasing $b_k\mid b_{k+1}$. The restrictions $\phi_i:S_i\to S$, $\phi_j:S_j\to S$ are surjective: their compact images contain the real line of evaluations $a\mapsto ta\bmod1$, dense by surjectivity at each finite stage. The difference homomorphism $D(x,y)=\phi_i(x)-\phi_j(y)$ is open: it is a quotient map from a compact space to a Hausdorff space, and the saturation of an open set under its kernel is open. The closure $W$ of the real line of *simultaneous* evaluations in $S_i\times S_j$ is a continuum with both projections onto, contained in $\ker D$. A connected open neighborhood of $W$ inside the inverse image of a small interval-times-Cantor chart would map to a connected open neighborhood in the chart. Thus FUPCON fails. Other factors do not help: take $W$ times the product of the other factors, and use the same open quotient.

#### Full projections force nonzero winding.

Assume first that there are finitely many factors, say $r$. Discard finitely many bonding levels so that all remaining prime supports are pairwise disjoint. Write $\pi_N:\prod_i S_i\to\mathbb T^r$ for the projection at stage $N$, with $\mathbb T=\mathbb R/\mathbb Z$. Let $M$ have full projections and let $O\supset M$ be open. The cylinder basis and compactness give an open $O_N\subset\mathbb T^r$ such that $M\subset\pi_N^{-1}(O_N)\subseteq O$. The component $U$ of $O_N$ containing $\pi_N(M)$ is open and path-connected. At any basepoint let $H\subseteq\mathbb Z^r$ be the group of winding vectors of loops in $U$.

Suppose all these loops have zero $i$th winding. The $i$th coordinate on $U$ then lifts to a continuous function $u:U\to\mathbb R$. Let $s_i:\mathbb R\to S_i$ denote the one-parameter subgroup with coordinate $t\bmod1$ at level $N$ and $t/(d_{i,k}/d_{i,N})\bmod1$ at levels $k>N$. The map $$x\longmapsto x_i-s_i\big(u(\pi_N(x))\big),\qquad x\in M ,$$ takes values in the totally disconnected kernel of the $N$th circle coordinate. It is constant by connectedness. Since $u(\pi_N(M))$ is bounded, $M$ would project into a translate of a bounded real-parameter segment. That segment meets each $N$th-coordinate fiber only finitely often, whereas each fiber is a Cantor set. This contradicts fullness. Thus the $i$th projection of $H$ is $k_i\mathbb Z$ with $k_i>0$.

#### Open components above $U$.

The fiber of $\pi_N$ is a translate of $D_*=\prod_i D_i$, where $D_i$ is the inverse limit of $\mathbb Z/(d_{i,k}/d_{i,N})\mathbb Z$ for $k>N$. A loop of winding $h$ translates the fiber by its image in $D_*$, by path lifting in the circle covers. Write $J$ for the closure in $D_*$ of the image of $H$. The closures *relative to $\pi_N^{-1}(U)$* of its path components correspond to the cosets of $J$ in the reference fiber. Indeed, the intersection of one path component with that fiber is one translate of the image of $H$; to obtain its intersection with any other fiber, transport along a path in $U$. In a simply connected open box the torus covers trivialize compatibly, and the path component there is the box times one such orbit. Its closure in that box is the box times the orbit closure. The resulting relative closures are disjoint, cover $\pi_N^{-1}(U)$, and are connected.

At any finite stage the cyclic fiber orders of different factors are pairwise coprime. A subgroup of their product therefore equals the product of its projections: multiplication by an integer equal to one modulo a chosen order and zero modulo the others isolates each coordinate. Passing through all finite stages gives $$J=\prod_i \overline{k_i\mathbb Z}=\prod_i k_i D_i .$$ Each factor on the right is open: $D_i/k_i D_i$ is compact Hausdorff with a dense cyclic subgroup of order at most $k_i$, hence finite. Thus every path-component closure described above is open. The connected $M$ lies in one, giving its required neighborhood inside $O$.

Finally, if $I$ is infinite, every neighborhood of compact $M$ contains a finite-coordinate open cylinder containing $M$, by a finite subcover. Apply the finite result to its projection, then multiply the resulting connected open set by all remaining factors. This proves the theorem.

# Related Work

Bellamy and Łysko proved that the square of a solenoid fails the property, and observed the reduction of infinite products to finite ones (Bellamy and Łysko 2014). Boroński, Illanes and Márquez proved the positive result for finite products of stationary solenoids with pairwise coprime degrees (Boroński, Illanes, and Márquez 2020). Nonhomeomorphic factors can nevertheless have overlapping prime tails. The counterexample answers the 2014 question in its full wording, while the winding argument covers nonstationary presentations as well. Prajs (Prajs 2008, Corollary 4.2) had already identified the same prime-tail criterion for *mutual aposyndesis* of *two* solenoids. These are different properties: mutual aposyndesis always holds for products of three or more solenoids (Prajs 2008, Remark 4.3), whereas FUPCON can fail. The classification is for one-dimensional solenoid groups, not all matchbox manifolds.

# AI Usage

OpenAI Dot found the graph obstruction, proved the criterion using winding and finite monodromy, compared the result with the cited theorems, and drafted this note. No formal verification is claimed.

# AI Reviewers

A second OpenAI Dot agent independently checked the original question, the quotient and graph obstructions, the winding argument, the open path-component closures, the Chinese remainder step, and the reduction to finite products.





Bellamy, David P., and Janusz M. Łysko. 2014. “Connected Open Neighborhoods of Subcontinua of Product Continua with Indecomposable Factors.” *Topology Proceedings* 44: 223–31.





Boroński, Jan P., Alejandro Illanes, and Emanuel R. Márquez. 2020. “Connected Neighborhoods in Cartesian Products of Solenoids.” *Fundamenta Mathematicae* 248: 309–20. <https://doi.org/10.4064/fm678-3-2019>.





Prajs, Janusz R. 2008. “Mutual Aposyndesis and Products of Solenoids.” *Topology Proceedings* 32: 339–49.




