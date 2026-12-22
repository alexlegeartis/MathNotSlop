# Original question

Laitila, Nieminen, Saksman and Tylli ask:

> Is there a Banach space $E$ of scalar-valued analytic functions on the disk and an analytic disk map $\varphi$ for which $C_\varphi\in\mathcal S(E)\setminus\mathcal K(E)$? *Laitila et al., Problem 4.3(4), p. 17 (2016) (Laitila et al. 2017).*

Strict singularity means that the operator is not bounded below on any infinite-dimensional subspace. The question allows the choice of $E$; we do not claim a counterexample on a Hardy or Hardy–Orlicz space.

# The space

Let $O$ be the positive odd integers. Write $$f(z)=a_0+\sum_{m\in O}\sum_{k\geq0}a_{k,m}z^{2^km},\qquad
 w_{k,m}=2^{-(k-1)^2}m^{-(k-1)}\quad(k\geq1).$$ Use the norm $$\|f\|_E^2=|a_0|^2+\|(a_{0,m})_m\|_2^2+
 \|(w_{k,m}a_{k,m})_{k\geq1,m}\|_4^2.$$ For $n=2^km$ and $k\geq1$, one has $\log(1/w_{k,m})\leq(\log n)^2/\log2$. Consequently the coefficient of $z^n$ is bounded by $\|f\|_E\exp((\log n)^2/\log2)$; this also holds for $k=0$. On every disk $|z|\leq r<1$ these coefficient bounds give a convergent majorant proportional to $\|f\|_E$. Thus the coefficient description defines analytic functions, with a continuous embedding into the compact-open topology. By uniqueness of power series, $E$ is isometric to the $\ell^2$-sum of $\mathbb C$, $\ell^2(O)$ and $\ell^4(\mathbb N_{\geq1}\times O)$. In particular it is complete and uniformly convex. Polynomials are dense by finite-coordinate truncation.

# The operator

Composition by $\varphi(z)=z^2$ increments $k$ by one. In normalized coordinates it is the identity on the constants, the inclusion $J:\ell^2(O)\to\ell^4(O)$ into level $1$, and a weighted shift $S$ from positive levels $k$ to $k+1$. Its weights are $2^{-2k+1}/m$. They tend to zero off finite sets, so $S$ is compact by finite-coordinate truncation in operator norm. The ranges of the inclusion and shift are disjoint coordinate sectors; since both are contractions and $(x^4+y^4)^{1/2}\leq x^2+y^2$ for $x,y\geq0$, composition is a contraction.

For completeness, $J$ is strictly singular. In any infinite-dimensional closed subspace of $\ell^2(O)$, choose an orthonormal sequence. Its coordinates tend to zero. Passing successively to later vectors and then extending each coordinate cutoff gives a subsequence $u_j$ with successive disjoint coordinate truncations $v_j$ satisfying $\|u_j-v_j\|_2\leq2^{-j}$. Each $\|v_j\|_4\leq1$. The vectors $N^{-1/2}\sum_{j=1}^N u_j$ have $\ell^2$-norm one and $\ell^4$-norm at most $N^{-1/4}+N^{-1/2}$, using disjointness and the triangle inequality. A lower bound on a nonclosed subspace would extend to its closure. By the operator-ideal property of strict singularity, and since the rest of the operator is compact, $C_\varphi$ is strictly singular.

For $m$ odd and tending to infinity, the monomials $z^m$ are weakly null unit vectors in the odd block. Their images $z^{2m}$ have norm one; thus every compact perturbation has norm at least one, proving the essential norm assertion. On the nonconstant sector, the first application takes values in the positive levels and the second applies the compact shift $S$. The square on constants has rank one, so $C_\varphi^2$ is compact.

# Related Work

The original paper (Laitila et al. 2017) proves rigidity for composition operators on the Hardy spaces $H^p$, and mentions a weakly compact but noncompact Hardy–Orlicz example as context for its question. Miihkinen, Pau, Perälä and Wang (Miihkinen et al. 2024) discuss strictly singular noncompact sequence-space inclusions and prove rigidity results for Volterra-type operators on Hardy spaces. Here the sequence-space inclusion is realized by literal scalar composition on a single analytic-function space.

# AI Usage

OpenAI Dot designed the coefficient space using the dyadic decomposition of the Taylor exponents and proved the embedding and operator assertions. No computer certificate is used.

# AI Reviewers

An independent OpenAI Dot review checked the exact original question, the analytic embedding, the strict singularity argument and the compactness assertions.





Laitila, Jussi, Pekka J. Nieminen, Eero Saksman, and Hans-Olav Tylli. 2017. “Rigidity of Composition Operators on the Hardy Space $H^p$.” *Advances in Mathematics* 319: 610–29. <https://doi.org/10.1016/j.aim.2017.08.029>.





Miihkinen, Santeri, Jordi Pau, Antti Perälä, and Maofa Wang. 2024. “Rigidity of Volterra-Type Integral Operators on Hardy Spaces of the Unit Ball.” *Banach Journal of Mathematical Analysis*. <https://doi.org/10.1007/s43037-024-00366-6>.




