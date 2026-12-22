# The question

Lipecki asked at Będlewo in June 2014 whether every atomless vector measure $\nu$ on a sigma algebra $\Sigma$ has a $c_0(\Gamma)$-valued vector measure $\widetilde\nu$ on $\Sigma$ with $L^1(\nu)=L^1(\widetilde\nu)$. The exact formulation appears as Problem 4.5 in Rodríguez (Rodríguez 2017, 13 of the preprint). The question concerns the same measurable functions on the same domain. We do not make a claim about abstract Banach-space isomorphisms.

# The measure

For $i\ge1$ let $\kappa_i=\aleph_i$, $m_i=2^{-i}$, and $\delta_i=2^{-i-1}$. Take the disjoint union of Bernoulli product spaces $\Omega_i=\{0,1\}^{\kappa_i}$, with independent coordinates of success probability $\delta_i$, and probability measure $\mu$ giving component $i$ mass $m_i$. Write $E_{i,\alpha}\subset\Omega_i$ for the success event of coordinate $\alpha$. For $a\in J=\prod_i\kappa_i$, set $g_a=\sum_i1_{E_{i,a_i}}$ and define $$\nu(A)=\left(\int_A g_a\,d\mu\right)_{a\in J}\in\ell^\infty(J).$$ Since $0\le g_a\le1$, this measure is countably additive with variation at most $\mu$. A countable collection of independent success events covers each component almost surely. Thus its null sets are precisely the $\mu$-null sets, and it is atomless: every positive-measure set has a positive intersection with some component and can be split there by a fresh coordinate. Indeed measurable sets depend on countably many coordinates, also modulo null sets after completion.

For bounded measurable $f$, the vector-measure norm is $$N(f)=\sup_{a\in J}\int |f|g_a\,d\mu.$$ To see this, positivity bounds the scalar variation of any signed dual functional by its lattice absolute value applied to $\nu$, and coordinate evaluations give the reverse bound. In particular $N(1_{\Omega_i})=m_i\delta_i$.

# Obstruction to a $c_0(\Gamma)$ representation

Suppose such a measure $\eta$ gives the same function space with an equivalent norm $N'$, with $C^{-1}N\le N'\le CN$, $C\ge1$. Since $\|\eta(A)\|\le N'(1_A)\le C\mu(A)$, the coordinate measures have densities $h_\gamma$ with respect to $\mu$. The dual of $c_0(\Gamma)$ is $\ell^1(\Gamma)$, so $$N'(f)=\sup_{\gamma\in\Gamma}\int|f|\,|h_\gamma|\,d\mu$$ for bounded $f$: each coordinate gives a lower bound, and the triangle inequality for scalar variation gives the upper bound. Let $\Gamma_i$ be the coordinates active on $\Omega_i$, meaning those with density nonzero there. The finite-coordinate cylinder algebra, of cardinality $\kappa_i$, is dense in measure on $\Omega_i$. Since $\eta$ is norm continuous for the measure metric, a coordinate active there is nonzero on at least one of these sets. Each vector $\eta(A)$ has at most countable support. Thus $|\Gamma_i|\le\kappa_i$.

For each $j$, choose $\alpha_j$ outside all countable coordinate sets on $\Omega_j$ on which the densities $h_\gamma|_{\Omega_j}$ depend, for $\gamma\in\bigcup_{i<j}\Gamma_i$. Such a coordinate exists because $\kappa_i<\kappa_j$ for $i<j$. Set $$f_j=\frac{1_{E_{j,\alpha_j}}}{m_j\delta_j},\qquad F_n=\sum_{j=1}^n f_j .$$ The same index $a$ can select all the indicated success events, hence $N(F_n)=n$. Fix a coordinate $\gamma$. Before its first active component the integrals vanish; in the first active component its contribution is at most $N'(f_j)\le C$. In each later component $j$, the chosen success event is independent of $h_\gamma$, so $$\int f_j|h_\gamma|\,d\mu
 =\frac{1}{m_j}\int_{\Omega_j}|h_\gamma|\,d\mu
 \le\frac{N'(1_{\Omega_j})}{m_j}\le C\delta_j .$$ Thus $N'(F_n)\le C(1+\sum_j\delta_j)$ for all $n$, a contradiction.

Even equality of raw integrable classes would give equivalent norms after discarding a $\mu$-null set. Indeed take a finite Rybakov control measure $\lambda$ of $\eta$ and remove a $\mu$-null set carrying its singular part. Raw equality persists upon restriction to functions extended by zero. If any positive $\mu$-measure set were now $\lambda$-null, it would meet some $E_{i,\alpha}$ in positive measure, supporting a measurable function finite at every point but with divergent integral against that coordinate of $\nu$. This function would be $\eta$-integrable as zero, a contradiction. So the two null ideals agree. Both vector-measure norms dominate $L^1$ for their respective finite Rybakov control measures, which are equivalent; the identity between the equal $L^1$ spaces therefore has closed graph. Its norms are equivalent, and the preceding proof still applies modulo the removed null set.

# The first possible density

Curbera’s separable result (Curbera 1994) and Rodríguez’s Theorem 3.2 (Rodríguez 2025) cover every density below $\aleph_\omega$ among atomless measures. Rodríguez’s Theorem 1.2 also gives equal-norm representations for homogeneous measures at arbitrary density. Our example has density at most $\aleph_\omega$, since simple functions are dense in vector-measure $L^1$ and bounded simple functions can be approximated in $N$ by finite-cylinder simple functions on finitely many components, using $N\le\|\cdot\|_{L^1(\mu)}$ there. For each fixed $i$, distinct indicators $1_{E_{i,\alpha}}$ are separated in $N$ by at least $m_i\delta_i(1-\delta_i)>0$, testing their difference against one of the corresponding events. Thus the density is exactly $\aleph_\omega$. The obstruction is genuinely nonhomogeneous.

# AI Usage

OpenAI Dot developed the increasing-density Bernoulli construction, checked the exact original attribution and later positive results, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review checked the cardinal support bound, the selection of independent coordinates, total variation, control measures, and the least density against known positive results.





Curbera, Guillermo P. 1994. “When $L^1$ of a Vector Measure Is an $AL$-Space.” *Pacific Journal of Mathematics* 162 (2): 287–303.





Rodríguez, José. 2017. “Open Problems in Banach Spaces and Measure Theory.” *Quaestiones Mathematicae* 40 (6): 811–32. <https://doi.org/10.2989/16073606.2017.1315749>.





———. 2025. “On Vector Measures with Values in $c_0(\kappa)$.” *Proceedings of the American Mathematical Society* 153 (2): 727–36. <https://doi.org/10.1090/PROC/17062>.




