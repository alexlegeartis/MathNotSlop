# The conjectures

For normalized analytic functions $f(z)=z+\sum_{n\ge2}a_nz^n$ and $g(z)=z+\sum_{n\ge2}b_nz^n$, write $$d_T(f,g)=\sum_{n\ge2}T_n|a_n-b_n|,\qquad
 \delta_T^*(A,B)=\sup_{f\in A,\,g\in B}d_T(f,g).$$ Use the papers’ notation $S,S^*,K,C$ for univalent, starlike, close-to-convex and convex functions, respectively. Their $Co(1)$ denotes the normalized concave univalent functions with a pole at $1$.

For $T_n=1/[n^2(n-1)]$, Bednarz and Sokół (Bednarz and Sokół 2010, Conjectures 1–2, p. 31) proposed $\delta_T^*(A,B)=\log 4$ with $A,B$ drawn from $S,S^*,K$ (the classes in their Corollary 3). They also proposed that the four distances for $(Co(1),S),(C,S),(C,S^*),(C,K)$ all equal $\pi^2/12+\log 4-1$. For $T_n=2^{-n}/n^2$, Shams et al. (Shams et al. 2014, 662–63) proposed $\delta_T^*(S,S)=\log(4/3)$ and that the $C$–$S$ distance is attained by the Koebe function paired with $z/(1+z)$. We refute all four claims.

# The two diameter bounds

Let $k(z)=z/(1-z)^2$ and $k_\omega(z)=z/(1-\omega z)^2$, where $\omega=e^{2\pi i/3}$. They belong to $S,S^*,K$. Each coefficient difference has modulus $n\sqrt3$ unless $3\mid n-1$, in which case it is zero. For the 2010 weights, $$d_T(k,k_\omega)=\sqrt3\sum_{\substack{j\ge1\\3\nmid j}}\frac1{j(j+1)}
 \ \ge\ \sqrt3\bigl(1-\zeta(2)/9\bigr)
 \ >\ \frac{43}{25}\frac{22}{27}\ >\ \frac75\ >\ \log4.$$ Here $\zeta(2)<5/3$ follows from $\pi<22/7$, and $e^{7/10}>2$ follows by summing the first four terms of its Taylor series. For the 2014 weights the terms $n=2,3$ alone give $\sqrt3/6>288/1000>\log(4/3)$, the latter by the fifth alternating Taylor partial sum for $\log(1+1/3)$.

# The opposite half-plane pair

Define $h_\theta(z)=z/(1-e^{i\theta}z)$ and fix $k(z)=z/(1-z)^2$. Set $$F(\theta)=d_T(k,h_\theta)=\sum_{n\ge2}T_n f_n(\theta),
 \qquad f_n(\theta)=\sqrt{n^2+1-2n\cos((n-1)\theta)}.$$ The conjectured pair corresponds to $\theta=\pi$. For either weight $F'(\pi)=0$. With $j=n-1$, $$f_n''(\theta)=\frac{n j^2\cos(j\theta)}{f_n(\theta)}
         -\frac{n^2j^2\sin^2(j\theta)}{f_n(\theta)^3}.$$ Since $n-1\le f_n\le n+1$, this differs from $j^2\cos(j\theta)$ by $O(n)$ uniformly in $\theta$. For the 2010 weights its weighted error is absolutely and uniformly summable, and the leading series with coefficient $T_nj^2=1/n-1/n^2$ is uniformly convergent on a closed neighborhood of $\pi$ by Dirichlet’s test. The first-derivative series is absolutely uniformly convergent there. For the 2014 weights all these series converge absolutely uniformly. Thus termwise differentiation to second order near $\pi$ is justified, and the individual terms at $\pi$ are $$T_n f_n''(\pi)
 = \frac{T_n(-1)^{n-1}n(n-1)^2}{n-(-1)^{n-1}} .$$ For the 2010 weights the terms at consecutive indices $2k,2k+1$ sum to $1/[2k(2k+1)]$. Hence $$F''(\pi)=\sum_{k\ge1}\frac1{2k(2k+1)}=1-\log2>0.$$ For the 2014 weights the terms at indices $2,3,4,5$ sum to $37/960$, and the negative even tail has absolute value at most $\sum_{n\ge6,\,n\ \mathrm{even}}2^{-n}=1/48$. Therefore $F''(\pi)>0$ also in this case. In each metric, $F(\theta)>F(\pi)$ at all sufficiently near distinct angles.

The 2010 conjectural value is exactly $F(\pi)$ by their Theorem 3, and the 2014 paper conjectures the same extremizing pair for its weights. All the $h_\theta$ are convex half-plane maps and the Koebe function is starlike and close-to-convex. For the $Co(1)$ pair in 2010, simultaneously rotate the two functions by the normalized precomposition $f(z)\mapsto e^{i\theta}f(e^{-i\theta}z)$, which preserves coefficient distance and turns $h_\theta$ into $h_0$. This last half-plane map has pole $1$ and convex complement, so it belongs to $Co(1)$ as defined in (Bednarz and Sokół 2010, 29). Thus all four individual cross-distances in the 2010 conjecture exceed its proposed value.

# Related Work

Azizi, Ebadian and Yalçın (Azizi, Ebadian, and Yalçın 2019, sec. 3) previously claimed refutations in the course of studying harmonic mappings. Their claimed analytic values at zero co-analytic part do not give valid refutations: for the 2010 weights the bound one is already exceeded by the second and fourth coefficients of opposite Koebe rotations. The claimed cross-bounds in both metrics are below even the second-coefficient contributions of the original pairs. For the 2014 univalent diameter, their displayed sharpness pair specializes to the Koebe function versus the identity, whose distance is $\log2-1/2$, not $\log(4/e)$. We give strict lower bounds from normalized analytic witnesses; we do not address exact diameters or the separate central-function problem.

# AI Usage

An OpenAI research agent found the two rotation witnesses and verified exact finite bounds. A separate agent audited the definitions and arithmetic, identified issues in the earlier claimed refutations, and derived the rotation-curvature calculation used in the proof.

# AI Reviewers

An independent review of the original witness checked the class membership, both weight conventions, and the exact arithmetic and tail estimates.





Azizi, Saman, Ali Ebadian, and Sibel Yalçın. 2019. “On T-Neighbourhoods of Harmonic Univalent Functions.” *Iranian Journal of Science and Technology, Transactions A: Science*. <https://doi.org/10.1007/s40995-018-00673-2>.





Bednarz, Urszula, and Janusz Sokół. 2010. “On T-Neighborhoods of Analytic Functions.” *Journal of Mathematics and Applications* 32: 25–32.





Shams, S., A. Ebadian, M. Sayadiazar, and J. Sokół. 2014. “T-Neighborhoods in Various Classes of Analytic Functions.” *Bulletin of the Korean Mathematical Society* 51: 659–66. <https://doi.org/10.4134/BKMS.2014.51.3.659>.




