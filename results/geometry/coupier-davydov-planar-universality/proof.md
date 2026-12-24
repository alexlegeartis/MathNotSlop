# Question and result

Coupier and Davydov [@cd Section 6] ask for a strengthening of asymptotic uniform distribution of planar symmetrization directions guaranteeing rounding of all convex bodies. Their Proposition 4 shows that uniform distribution alone fails. Their Theorem 1 establishes that Minkowski and Steiner universality (rounding every body from every tail) are equivalent. Earlier work of Bianchi et al. addresses deterministic convergence [@bbgv]. Ulivelli's recent theorem [@ulivelli] ensures convergence in shape after rotations, not convergence to a disk for a given sequence.

Write $\alpha_j$ for the reflection-axis angle modulo $\pi$ (normal angles differ by a fixed $\pi/2$), and $\Delta_j=\alpha_{j+1}-\alpha_j$. We show: $$\boxed{\text{universality}\quad\Longleftrightarrow\quad
       \sum_{j\ge1}\sin^2(k\Delta_j)=\infty\quad\text{for every }k\ge1.}$$ For Minkowski rounding from just a specified initial index $s$, the exact criterion is that for each $k$ either some $\cos(k\Delta_j)=0$ with $j\ge s$, or the series over $j\ge s$ diverges.

In particular it suffices that the empirical distribution of increments modulo $\pi$ tend to uniform, or that an empirical weak subsequential limit have a positive absolutely continuous component. Joint equidistribution of consecutive pairs of axes implies uniform increments. This is an explicit strengthening if the axes are also uniformly distributed; the exact criterion does not require marginal uniformity. An irrational fixed rotation $\alpha_j=j\beta$ modulo $\pi$ satisfies it.

# Proof

For a support function $h(\theta)$, Minkowski symmetrization replaces $h$ with $$P_\alpha h(\theta)=\tfrac12[h(\theta)+h(2\alpha-\theta)].$$ This is a contraction in the uniform norm and preserves the mean of $h$. On the real harmonic space with orthonormal coordinate basis $\cos k\theta,\sin k\theta$, it is the orthogonal projection onto the line spanned by $$v_k(\alpha)=(\cos k\alpha,\sin k\alpha).$$ Thus for $n\ge s$ the norm of the restricted product $P_{\alpha_n}\cdots P_{\alpha_s}$ is precisely $$\prod_{j=s}^{n-1}|\langle v_k(\alpha_{j+1}),v_k(\alpha_j)\rangle|
 =\prod_{j=s}^{n-1}|\cos(k\Delta_j)|.$$ If no factor vanishes, this tends to zero exactly when the sum of $\sin^2(k\Delta_j)$ diverges: take logarithms and use $\log(1-u)\le-u$ on $[0,1)$ and $\log(1-u)\ge-2u$ for $0\le u\le1/2$. Convergence of a finite sum of $\sin^2$ also implies only finitely many zero cosine factors, so a later tail has strictly positive product.

If every harmonic contracts along a specified tail, then every trigonometric polynomial converges uniformly under the sequence of projections to its constant term. Approximation of a continuous support function by trigonometric polynomials and uniform contractivity extend this to the support function itself. The constant is its positive mean, and uniform support function convergence is Hausdorff convergence to the centred disk.

Conversely, if the product for some $k$ fails to vanish along the tail, take $h(\theta)=1+\varepsilon\cos(k(\theta-\alpha_s))$ with $0<\varepsilon<1/(1+k^2)$. The inequality $h+h''>0$ makes this the support function of a strictly convex body. Its initial harmonic is on the first projection line; the oscillation has magnitude exactly $\varepsilon$ times the displayed product, so it cannot converge to a constant. This proves the fixed-tail characterization and the all-tail statement for Minkowski symmetrization. The Steiner version follows directly from [@cd Theorem 1], with no claim that individual fixed-start criteria coincide.

For the sufficient distributional condition, the continuous test function $\sin^2(k\cdot)$ has positive integral under any measure with nonzero absolutely continuous part; under the uniform law its integral is $1/2$. An empirical subsequence with positive limiting integral implies the sum diverges. For irrational $\beta/\pi$, each summand in the rotation example is a fixed positive number. This completes the proof.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the adjacent-angle harmonic product criterion and wrote the proof, using the original authors' equivalence theorem as a cited input. No formal verification is claimed.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate review checked the primary statement, the projection product and the support-function witness, and distinguished fixed-start rounding from all-tail universality.

Part of SLOP: Small and Large Open Problems in Mathematics with AI at scale.
