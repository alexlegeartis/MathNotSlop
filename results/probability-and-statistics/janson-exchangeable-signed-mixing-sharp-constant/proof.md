# Proof

# Main result

Let $Q$ be an $n$-exchangeable probability law on $S^n$, for arbitrary measurable $S$. A signed mixing measure $\xi$ represents $Q$ if $Q=\int p^{\otimes n}\,d\xi(p)$ over the space of probability measures on $S$ equipped with the evaluation sigma-field.

::: theorem
**Theorem 1**. *The smallest universal bound on the total variation mass of a signed mixer is $$\kappa(n)=\frac1{n!}\sum_{k=1}^n\binom nk k^n.$$ If $u>0$ solves $ue^u=e^{-1}$, then $$\kappa(n)\sim\frac{u^{-n}}{\sqrt{2\pi n(1+u)}}.$$ Uniformly ordering $n$ distinct labels attains the bound, and its optimal signed mixer is unique.*
:::

This answers the first question in §4.8 of [@jky] and Problems 7.2 and 7.3 of [@janson]; the equivalent positive polarization constant is identified by their previous work. The separate subgroup question and fixed-alphabet questions are not claimed here.

# Exact dual certificate

For a deterministic tuple $(x_1,\ldots,x_n)$, set $p_J=|J|^{-1}\sum_{j\in J}\delta_{x_j}$ for nonempty $J\subset[n]$. The usual inclusion--exclusion polarization identity gives a signed mixer $$\xi_x=\frac1{n!}\sum_{\varnothing\ne J\subset[n]}
          (-1)^{n-|J|}|J|^n\delta_{p_J}$$ for its symmetrized product law: expanding on indexed tuples, the coefficient is $1/n!$ when all $n$ indices appear and zero otherwise. Averaging this mixer over an exchangeable random tuple gives the asserted upper bound. The empirical maps are measurable on the evaluation sigma-field; the identity on rectangles extends to the product sigma-field.

For sharpness, let $Q_*$ denote the uniform law on all permutations of $n$ distinct labels and let $e_r(p)$ be the elementary symmetric polynomial of degree $r$ in the probability vector $p$. A polynomial $F(p)=\sum_{r=1}^n a_r e_r(p)$ attains its maximum and minimum over the simplex at vectors uniform on their positive support. Indeed, choose an extremizer with fewest positive coordinates. If two positive coordinates are unequal, hold their sum fixed; $F$ is affine in their product. An interior product can be extremal only when this affine function is constant, in which case merging the coordinates gives a smaller support with the same value.

Writing $v_k$ for a uniform $k$-support vector, the evaluations $e_r(v_k)=\binom kr k^{-r}$ form a triangular matrix with positive diagonal. Choose coefficients so $F(v_k)=(-1)^{n-k}$, whence $\|F\|_\infty=1$. For any mixer of $Q_*$, $\int r!e_r\,d\xi=1$ because the first $r$ draws are pairwise distinct. Thus $\int F\,d\xi$ is the same for all mixers. Evaluated using $\xi_x$ above, it equals $\kappa(n)$, so $\|\xi\|\ge\kappa(n)$.

For uniqueness, an extremizer with a prescribed positive support of size $k$ has a barycentric extremizer on that same support: maximize the product of its coordinates in the closed face at the same extreme value. A nonuniform maximizer has two unequal positive coordinates and equalizing them increases this product while preserving $F$. Now any nonuniform extremizer could also be merged to an extremizer with support $k-1$, implying two consecutive barycenters have the same sign, contradiction. Equality in the norm bound thus forces the mixer to be supported on the barycenters with the prescribed signs. Their product laws are linearly independent: evaluating on tuples using exactly the distinct labels in $I$ gives a triangular system indexed by nonempty $I$, with nonzero diagonal.

# Growth rate

Put $h(x)=-x\log x-(1-x)\log(1-x)$ and $\phi(x)=h(x)+\log x$. The strictly concave $\phi$ has its unique maximum $u$ at $x_*=(1+u)^{-1}$, since $\log u+1+u=0$. Stirling's formula and discrete Laplace asymptotics yield $$\sum_{k=1}^n \binom nk (k/n)^n
 \sim \frac{e^{nu}}{\sqrt{x_*(1-x_*)|\phi''(x_*)|}}
 =\frac{e^{nu}}{\sqrt{1+u}}.$$ For completeness the entropy bound gives exponentially negligible terms outside any fixed neighborhood of $x_*$, and uniform Stirling there followed by the Gaussian Riemann sum gives the displayed equivalent. Multiplication by $n^n/n!\sim e^n/\sqrt{2\pi n}$ proves the result since $e^{1+u}=1/u$.

# Finite extendibility

Suppose $N\ge n$ and the law admits an $N$-exchangeable extension. The exact universal norm constant is $$\kappa(n,N)=\min_{1\le k_1<\cdots<k_n\le N}
       \sum_{i=1}^n\frac{k_i^{n-1}}{\prod_{j\ne i}|k_i-k_j|}.$$ To prove this, the extremal candidate is the uniform ordered $n$-tuple of distinct labels among $N$. Let $U_k$ denote the uniform measure over barycenters of $k$-subsets of those labels. A mixture $\sum w_k U_k$ represents that law if $\sum w_k=1$ and $\sum w_k k^{-j}=0$ for $1\le j<n$: a tuple with $r$ distinct labels has probability $(k)_r/[k^n(N)_r]$ under $U_k$, a polynomial in $1/k$ of degree at most $n-1$ times $1/(N)_r$, with the correct constant term. Minimize $\sum|w_k|$ under the moment equations. Its finite LP dual maximizes $P(0)$ over polynomials of degree at most $n-1$ with $|P(1/k)|\le1$. The basis $\prod_{i=0}^{r-1}(1-it)$, $1\le r\le n$, lifts this dual polynomial to $\sum a_r r!e_r(p)$ on the $N$-simplex. The extremum argument ensures magnitude at most one everywhere, and every representation integrates the lift to $P(0)$. This proves optimality without restricting the mixer in the lower bound. An optimal LP basic solution has at most $n$ nonzero weights; fewer cannot reproduce evaluation at zero of every degree-$<n$ polynomial. On $n$ chosen nodes $1/k_i$ the unique weights are the Lagrange weights at zero, giving the formula. Pushing forward this signed mixer by an arbitrary deterministic $N$-tuple, then averaging, proves the universal bound and the distinct-label law proves sharpness.

#### Scope and prior.

The classical inclusion--exclusion identity and Janson's signed representation theorem are prior; the alternating dual certifies the exact best constant. The fixed binary-alphabet question is already implied by the sharp coefficient bounds of Lubinsky--Ziegler [@lz]; we make no claim of a new solution there.

#### AI Usage.

OpenAI Dot derived the alternating dual certificate, uniqueness proof and sharp asymptotics.

#### AI Reviewers.

Independent mathematical and source review checked the extremum principle, identification of the original problems, and finite LP duality.
