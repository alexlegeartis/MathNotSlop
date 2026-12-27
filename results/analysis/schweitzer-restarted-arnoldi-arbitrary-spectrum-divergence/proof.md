::: slopquestion
Given a Stieltjes function $g$, prescribed eigenvalues $\mu_1,\ldots,\mu_n\in\mathbb C\setminus(-\infty,0]$, and $m<n$, must some matrix with this spectrum and starting vector give nonconvergent restarted Arnoldi iterates for $g(A)b$?
:::

#### Statement.

Let $\nu$ be a nonzero nonnegative Borel measure on $[0,\infty)$ with $\int (1+t)^{-1}\,d\nu(t)<\infty$ and $$g(z)=\int_0^\infty\frac{d\nu(t)}{z+t}.$$ Fix a multiset $\mu_1,\ldots,\mu_n\in\mathbb C\setminus(-\infty,0]$, $n\ge2$, and a target $F>1$. We construct a single matrix $A$ with these eigenvalues and a unit vector $b$ such that, simultaneously for every $1\le m<n$, $$\limsup_{\ell\to\infty}
\|g(A)b-g_m^{(\ell)}\|_2^{1/\ell}>F,$$ where $g_m^{(\ell)}$ is the standard restarted Arnoldi approximation after $\ell$ full restart cycles. All Krylov compressions have spectrum in the slit plane and all iterations are defined. The zero function, if admitted literally, is the trivial exception.

#### Choice of matrix.

Put $P(t)=\prod_{i=1}^n(t+\mu_i)$ and $a=\inf\operatorname{supp}\nu$. Then $a$ is finite and $P(a)\ne0$. Let $R=F^n$. Choose a disk $U$ centered at $a$ so small that $$|P(w)-P(a)|<|P(a)|/(8R)\qquad(w\in U).$$ The curve $\mathcal C=P([0,\infty))$ is closed, because $|P(t)|\to\infty$, and has empty interior, since each compact interval has a Lipschitz polynomial image of planar measure zero. By the open mapping theorem, choose $w_*\in U$ with $s_*=P(w_*)\notin\mathcal C$. Set $c=-s_*$ and $Q(t)=P(t)+c$. We have $c\ne0$, $Q(t)\ne0$ for $t\ge0$, and $$P(U)\subset D=\{s:|s+c|<|c|/R\}.$$ Indeed $|P(w)-s_*|<|P(a)|/(4R)$ while $|s_*|\ge(1-1/(8R))|P(a)|$. Factor the monic polynomial $Q(t)=\prod_{i=0}^{n-1}(t+d_i)$; each $d_i$ lies outside $(-\infty,0]$.

Use the cyclic bidiagonal construction from [@schweitzer2016]. In the standard basis indexed by $0,\ldots,n-1$, set $$A e_i=d_i e_i+\sigma_i e_{i+1},\qquad e_n=e_0,\qquad
 \prod_{i=0}^{n-1}(-\sigma_i)=c,\quad b=e_0.$$ All $\sigma_i$ are nonzero. Its determinant satisfies $\det(A+tI)=Q(t)-c=P(t)$, proving exact spectral prescription, including multiplicities.

#### Actual cycle-end component errors.

Write $$r(t)=c/Q(t),\quad B_k(t)=\prod_{i=k+1}^{n-1}(t+d_i),\quad
 \beta_k=\prod_{i=0}^{k-1}(-\sigma_i).$$ Empty products equal one. For each shift $t\ge0$, a length-$m$ FOM cycle begun with a residual proportional to $e_i$ uses precisely the $m$ consecutive cyclic coordinate vectors starting at $i$. Because $m<n$ and all $\sigma_i\ne0$, the next Arnoldi vector exists, and the compression is lower bidiagonal up to basis phases, with diagonal entries among the $d_i$.

Its correction is consequently identical to $m$ sequential coordinate updates: divide the current residual coefficient by $t+d_i$, add the result to coordinate $i$, and pass the new residual to coordinate $i+1$ with multiplier $-\sigma_i/(t+d_i)$. A full circuit multiplies the residual by $r(t)$. The number of visits to coordinate $k$ after $L=m\ell$ steps is $$h_k(L)=\left\lfloor\frac{L+n-1-k}{n}\right\rfloor.$$ Thus the approximate shifted-system component is $$x_{m,k}^{(\ell)}(t)=
 \frac{\beta_k}{\prod_{i=0}^{k}(t+d_i)}
 \sum_{q=0}^{h_k(L)-1}r(t)^q .$$ An empty sum is zero. Solving the cyclic system by substitution gives the exact component as the same prefactor divided by $1-r(t)=P(t)/Q(t)$, which does not vanish. Subtracting yields $$e_{m,k}^{(\ell)}(t)=
 \beta_k\,\frac{B_k(t)}{P(t)}r(t)^{h_k(L)}.$$ For each fixed iterate all these integrals exist by local boundedness and $O(1/t)$ decay at infinity. The standard shifted FOM integral identity [@schweitzer2016; @frommer2014quad] (the original equation (4.1)) now gives the actual matrix-function error component as $$(g(A)b-g_m^{(\ell)})_k=
 \beta_k M_{B_k}(h_k(m\ell)),\quad
 M_B(q)=\int_0^\infty \frac{B(t)}{P(t)}r(t)^q\,d\nu(t).$$ Here $B$ has degree at most $n-1$. Crucially, for each $k$ the sequence $h_k(m\ell)$ starts at zero, increases by either zero or one, and tends to infinity. Every nonnegative integer therefore occurs at an actual cycle end, and $h_k(m\ell)/\ell\to m/n$.

#### From a proposed growth bound to analytic continuation.

Suppose for some $m$ the stated limsup were at most $F$. Since $\beta_k\ne0$ and every exponent occurs, the component formula implies $$\limsup_{q\to\infty}|M_{B_k}(q)|^{1/q}\le F^{n/m}\le R .$$ The $n$ polynomials $B_k$ are monic with distinct degrees $n-1-k$, hence form a basis for degree at most $n-1$. The same bound holds for every monomial $t^j$, $0\le j<n$. Accordingly $$L_j(z)=\sum_{q=0}^\infty M_{t^j}(q)z^q$$ is holomorphic for $|z|<1/R$. For sufficiently small $|z|$, boundedness of $r$ on $[0,\infty)$ and integrability of $t^j/P(t)$ allow geometric summation under the integral. Set $s=c(z-1)$ and define the genuine transforms $$H_j(s)=\int_0^\infty\frac{t^j}{P(t)-s}\,d\nu(t)
 \qquad(s\notin\mathcal C).$$ They are holomorphic off the closed curve: locally the denominator is bounded away from zero on compact $t$-intervals and the integrand is $O(1/t)$ uniformly in the tail. Since $0\notin\mathcal C$, $H_j(0)$ is defined. Near $s=-c$ we obtain $$L_j((s+c)/c)
 =\int \frac{t^j(P(t)+c)}{P(t)(P(t)-s)}\,d\nu(t)
 =\frac{s+c}{s}H_j(s)-\frac{c}{s}H_j(0).$$ Consequently $$\widetilde H_j(s)=\frac{sL_j((s+c)/c)+c H_j(0)}{s+c}$$ is a holomorphic continuation of $H_j$ from a neighborhood of $-c$ to the entire disk $D$. The apparent pole at $s=-c$ is removable since $L_j(0)=H_j(0)$; zero lies outside $D$ because $R>1$.

Write the polynomial divided difference as $$\frac{P(t)-P(w)}{t-w}=\sum_{j=0}^{n-1}b_j(w)t^j.$$ Its coefficients are polynomial in $w$, even at critical points of $P$. Since $P(U)\subset D$, the function $$G(w)=\sum_{j=0}^{n-1}b_j(w)\widetilde H_j(P(w))$$ is holomorphic on $U$. In a neighborhood of $w_*$, the genuine transforms are defined and coincide with their continuations (because $P(w_*)=-c\notin\mathcal C$); hence cancellation in the integrand gives $$G(w)=\int_0^\infty\frac{d\nu(t)}{t-w}.$$ The slit disk $U\setminus[a,\infty)$ is connected and contains $w_*$, so by the identity theorem $G$ continues the genuine Stieltjes transform through the point $a$.

#### Contradiction at the first support point.

Such continuation is impossible for a nonzero positive measure. Suppose the transform extends to $|w-a|<\delta$. At $w_0=a-\delta/4$ its Taylor coefficients are $$c_q=\int (t-w_0)^{-q-1}\,d\nu(t)\ge0 .$$ The Taylor series converges for any real $\delta/4<h<\delta/2$, because the continuation is holomorphic on the disk of radius $3\delta/4$ around $w_0$. But $\nu([a,w_0+h))>0$ by definition of the first support point. By Tonelli, $$\sum_{q\ge0}c_qh^q
 =\int \sum_{q\ge0}\frac{h^q}{(t-w_0)^{q+1}}\,d\nu(t)
 =+\infty,$$ since the geometric series diverges on that positive-measure set. This contradiction proves the assertion, including simultaneous failure for all $m$ and the arbitrarily large limsup bound.

#### Historical scope and prior work.

The cyclic matrix and the relation between restarted Arnoldi and shifted FOM are due to the cited authors; the new step is the component-moment extraction and analytic continuation argument. Schweitzer's June 2014 preprint [@schweitzer2014], Section 3, asserted a related conclusion based on inferring divergence of the vector integral from pointwise diverging errors on an interval. The published 2016 version explicitly identified the cancellation gap on pp. 143--144 and formulated Conjecture 4.1 instead. The present proof supplies that missing step without imposing real spectra or directional alignment. Earlier work [@frommer2014conv] establishes convergence in important positive-definite settings and gives specific numerical divergence examples; its harmonic-Arnoldi modification is not the algorithm treated here. We make no claim of absolute priority.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the exact cycle-end component formulas and the divided-difference analytic continuation argument, and checked the earlier preprint's withdrawn vector-cancellation inference against the final primary article. The proof uses no numerical estimates or computer search. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original Conjecture 4.1 and the withdrawn cancellation argument, cyclic coordinate updates, component moment extraction, analytic continuation and positive-measure endpoint contradiction.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
