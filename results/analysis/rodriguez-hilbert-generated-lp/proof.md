# Priority correction (26 December 2026)

This note was first posted on 22 December 2026. [Fang, Zhang, Xu and Liu, arXiv:2611.34164v1](https://arxiv.org/html/2611.34164v1), submitted on 25 November 2026, already answered Rodríguez's Problem 1.3 affirmatively and explicitly. Their Corollary 6 proves the stronger result that every closed subspace of L^r(μ), for arbitrary measures μ and r≥2, is Hilbert generated. Their general theorem uses transfinite induction on smoothness and projections. We retain the Maharam–Walsh argument below as an alternative constructive proof, not a new resolution of the original question. No new solved-question credit is claimed.

# The question

Problem 1.3 in (Rodríguez 2017, 3 of the preprint) asks whether $L^p(\mu)$ is Hilbert generated for every finite measure $\mu$ and $2<p<\infty$. Hilbert generated means there is a bounded linear operator from a Hilbert space with dense range in the space itself. Being isomorphic to a subspace of a Hilbert-generated space, known for superreflexive spaces, is weaker.

# Construction

Maharam’s decomposition (Maharam 1942; Fremlin 2002) identifies the finite measure algebra, after normalizing each nonzero component, with a countable disjoint sum of unbiased Bernoulli cubes $\{-1,1\}^{I_j}$ of arbitrary cardinalities, including singleton cubes for atoms. Multiplying the restriction to component $j$ by the $p$-th root of its mass gives an isometric identification of $L^p(\mu)$ with the unweighted $\ell_p$-sum of the normalized factors. The zero measure is immediate.

On an unbiased cube let $w_J=\prod_{i\in J}\epsilon_i$, for $J\subseteq I$ finite, be the Walsh characters. Choose an integer $m$ with $2m\ge p$ and put $\rho=1/(2m)$. The classical Bonami–Beckner noise multiplier (Bonami 1970; Beckner 1975) sends $w_J$ to $\rho^{|J|}w_J$. Here is a sufficient elementary bound. On a single bit, for real $a,b$, $$\frac{(a+\rho b)^{2m}+(a-\rho b)^{2m}}{2}
 =\sum_{k=0}^m {2m\choose 2k}\rho^{2k}a^{2m-2k}b^{2k}
 \le (a^2+b^2)^m ,$$ using ${2m\choose 2k}\rho^{2k}\le 1\le{m\choose k}$. Two $L^2$-to-$L^{2m}$ contractions tensorize: apply one factor inside the other $L^{2m}$ norm, use Minkowski to move the inner $L^2$ norm outside, and apply the other estimate. Induction therefore gives the same bound on all finite-coordinate polynomials, independently of the number of coordinates. The $L^p$ norm is no larger on a probability space.

Cylinder sets approximate every measurable set in measure: the class approximated by the finite-coordinate algebra is a sigma algebra by finiteness of the measure, and completion only adds null modifications. Consequently Walsh polynomials are dense in $L^2$ and $L^p$. The multiplier extends to a contraction $T_j:L^2_j\to L^p_j$, and its range contains every Walsh polynomial because each multiplier is nonzero. Its kernel is zero since every Walsh coefficient of $T_j f$ is the corresponding coefficient of $f$ multiplied by a nonzero constant.

Finally $(f_j)\mapsto(T_j f_j)$ maps $(\bigoplus_j L^2_j)_2$ contractively into $(\bigoplus_j L^p_j)_p$, since the $\ell_p$ norm is at most the $\ell_2$ norm. It is injective and contains every finite-support family of Walsh polynomials in its range. Hence its range is dense.

# Arbitrary measures

The same construction works for every measure if $2\le p<\infty$. Indeed, a maximal family of pairwise essentially disjoint positive finite-measure sets $E_i$ exists by Zorn’s lemma. Each finite-measure set $F$ meets at most countably many $E_i$ in positive measure, and the remainder after removing these is null by maximality. Applying this to the sets $\{|f|>1/n\}$ gives the isometric decomposition $L^p(\mu)=(\bigoplus_i L^p(E_i))_p$, even for a nonlocalizable measure. Each element uses only countably many components. For $p\ge2$ the coordinatewise contraction above still works.

For $1\le p<2$, the same decomposition is Hilbert generated exactly when the family is countable. The countable case follows by using the inclusions on normalized finite components and a positive summable diagonal weight in the assembly. Otherwise normalized component averages give a quotient onto $\ell_p(I)$ for uncountable $I$. If $S:H\to\ell_p(I)$ were dense-range, averaging the squared Hilbert norms of signed sums of $S^*e_i^*$ for $i$ in a finite set $F$ would give $$\sum_{i\in F}\|S^*e_i^*\|^2\le\|S\|^2|F|^{2/q},
 \qquad 1/p+1/q=1,$$ with exponent zero at $p=1$. This forces at most countably many nonzero coordinates. Countability of the family means there is a countable union $U$ of finite-measure sets with $\mu(F\setminus U)=0$ for every finite-measure $F$; it need not cover the whole measure space modulo globally null sets.

# Related work

The proof uses the classical measure-algebra decomposition and noise estimate. Rodríguez reports the separable and density-$\omega_1$ cases already known. Fang, Zhang, Xu and Liu (2026), Corollary 6, previously settle the unrestricted original and Proposition 7 gives the related separable-range obstruction. This note gives an alternative constructive proof and direct companion argument; it does not claim priority.

# AI Usage

OpenAI Dot selected the original problem, constructed the dense-range map by combining Maharam decomposition and the cube multiplier, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review checked the exact primary scope, tensorized estimate, density and injectivity, and the arbitrary-measure decomposition and signed-adjoint obstruction.





Beckner, William. 1975. “Inequalities in Fourier Analysis.” *Annals of Mathematics* 102 (1): 159–82.





Bonami, Aline. 1970. “Étude Des Coefficients de Fourier Des Fonctions de $L^p(G)$.” *Annales de l’Institut Fourier* 20 (2): 335–402.





Fremlin, David H. 2002. *Measure Theory, Volume 3: Measure Algebras*. Torres Fremlin.





Maharam, Dorothy. 1942. “On Homogeneous Measure Algebras.” *Proceedings of the National Academy of Sciences* 28: 108–11.





Rodríguez, José. 2017. “Open Problems in Banach Spaces and Measure Theory.” *Quaestiones Mathematicae* 40 (6): 811–32. <https://doi.org/10.2989/16073606.2017.1315749>.





Fang, Zhiyao, Wenwen Zhang, Ying Xu, and Qi Liu. 2026. “The Modulus of Smoothness and ℓ_p-Generation.” [arXiv:2611.34164](https://arxiv.org/abs/2611.34164), submitted November 25, 2026.
