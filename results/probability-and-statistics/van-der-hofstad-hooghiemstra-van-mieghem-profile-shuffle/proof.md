::: slopquestion
Find a probabilistic interpretation of the profile product identity (11) in a uniform random recursive tree.
:::

Let $X_N^{(k)}$ be the number of depth-$k$ vertices in the uniform increasing tree on $[N]$, rooted at $1$. The known identity for $k\le l$ is $$\mathbb E X_N^{(k)} X_N^{(l)}
 =\sum_{j=0}^k {2j+l-k\choose j+l-k}\mathbb E X_N^{(j+l)}.$$

# An invertible shuffle

For two marked vertices $u,v$ at depths $k,l$, let the lowest common ancestor have depth $r$. Their union core has common stem of length $r$, private branches of lengths $a=k-r,b=l-r$, and $d=k+l-r$ nonroot vertices. The ordered list of core labels first gives the common stem, then a shuffle of the two private branches. Record the shuffle word of $a$ symbols $U$ and $b$ symbols $V$. Reset core parents to form the single chain in increasing label order, and leave all other parents unchanged. This again gives an increasing tree, with a marked depth-$d$ endpoint. The original tree is recovered by splitting the chain after the first $r$ labels according to the shuffle word and restoring the two branch paths. Every step preserves the lower-label parent property; zero-length branches and coincident marks are included.

All increasing trees have the same weight $1/(N-1)!$. The expected number of marked pairs with common-ancestor depth $r$ is therefore $${k+l-2r\choose k-r}\mathbb E X_N^{(k+l-r)}.$$ Summing over $r$ and putting $j=k-r$ proves exactly the identity and explains its coefficients.

For $p$ ordered marked vertices at depths $k_i$, consider the abstract rooted union shape $S$ with distinguishable marks (allowed to coincide). Every branch contains a mark, so no nontrivial automorphism fixes all marks. Let $d$ be the number of nonroot vertices and $e(S)$ the number of linear extensions of their ancestor order. The same flattening, recording an extension instead of a binary shuffle, gives $$\mathbb E\prod_{i=1}^p X_N^{(k_i)}
 =\sum_S e(S)\mathbb E X_N^{(d)},\qquad
 e(S)=\frac{d!}{\prod_{v\ne\mathrm{root}}s(v)},$$ where $s(v)$ is the subtree size. The latter is the elementary tree hook-length formula, proved recursively by interleaving subtree extensions.

# Private and shared path lengths

Use root label $0$ and vertices $0,\ldots,n$. Let $D_i$ be depth and $L_{ij}$ common-ancestor depth, and set $$Q_{ij}=x^{D_i-L_{ij}}y^{D_j-L_{ij}}z^{L_{ij}},\quad
 A_n(w)=\prod_{k=1}^n(1+w/k),\quad
 B_n=\mathbb E\sum_{i,j=0}^n Q_{ij}.$$ Uniform parent choice gives $\mathbb E\sum_{i=0}^n w^{D_i}=A_n(w)$ and $$B_n=(1+(x+y)/n)B_{n-1}+(z/n)A_{n-1}(z),\quad B_0=1.$$ Indeed each pair with exactly one new endpoint contributes a factor $x$ or $y$ times the average over the new parent; the diagonal contributes $(z/n)A_{n-1}(z)$. Writing $a=x+y,b=z$, substitution verifies $$B_n=\frac{aA_n(a)-bA_n(b)}{a-b}$$ with the removable coincident case interpreted by differentiation.

For $1\le m<n$ let $V_{m,j}=\mathbb E\sum_{i=0}^jQ_{mi}$. At $j=m$ this is $(xB_{m-1}+z A_{m-1}(z))/m$. For each later $j$, the new endpoint contributes $yV_{m,j-1}/j$, so $$\mathbb E Q_{mn}=\frac{y}{nm}
 \left(\prod_{k=m+1}^{n-1}(1+y/k)\right)
 (xB_{m-1}+zA_{m-1}(z)).$$ When one endpoint is the root, $\mathbb E Q_{0n}=yA_{n-1}(y)/n$; coincident endpoints reduce to the depth law. This is a polynomial identity, including zero parameters. It recovers earlier marginal depth and distance laws [@kw; @kp]. For independent edge increments with transform $f$, the full joint path-sum transform follows by substituting $x=f(s),y=f(t),z=f(s+t)$.

As a concrete consequence for the random geometric series $x_j=2x_{P_j}$ with $x_0=1$ [@bnk], substituting $x=y=2,z=4$ and $A_n(4)={n+4\choose4}$ gives, for $1\le m<n$, $$\mathbb E[x_m x_n]=\frac{(n+1)(m+3)}6
 [3+4(H_{m+3}-H_4)] .$$ Using $\mathbb E x_n=n+1$ and $\operatorname{Var}x_n=n(n-1)(n+1)/6$ yields $\operatorname{Cov}(x_m,x_n)\sim(2/3)mn\log m$ as $m\to\infty$, uniformly in $n>m$. This concerns the multiplicative observable rather than the depth covariance already studied in the literature. Only the original requested interpretation is counted separately here.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent developed the marked-core bijection and two-vertex generating function, and compared the known profile and distance formulas. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot checked the inverse map, ordered marks and degenerate cases, and the recurrence and its polynomial solution.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
