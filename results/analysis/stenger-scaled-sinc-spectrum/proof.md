# The question

Stenger (1997, Theorem 2.8 and p. 307, item 2) introduced the sinc integration matrix with entries $I^{(-1)}_{ij}=\tfrac12+\operatorname{Si}(\pi(i-j))/\pi$, where $\operatorname{Si}(s)=\int_0^s\sin(u)/u\,du$. Han and Xu (Han and Xu 2014, concluding remarks) proved that its eigenvalues lie in the open right half-plane and asked whether this remains true for $I^{(-1)}D$, and more generally for $A(\omega)D$, where $A(\omega)=\omega\mathbf1\mathbf1^{\mathsf T}+K$ on the same integer grid, $\omega>0$, and $D$ is positive diagonal. We answer both questions affirmatively. Their separate arbitrary skew-matrix class is not the sine-integral class.

#### Theorem.

Let $x_1,\dots,x_m$ be distinct real numbers, set $K_{ij}=\operatorname{Si}(\pi(x_i-x_j))/\pi$, and let $D$ be a real diagonal matrix with positive diagonal entries. For every $\omega>0$, the eigenvalues of $(\omega\mathbf1\mathbf1^{\mathsf T}\pm K)D$ have strictly positive real parts.

# Proof

It suffices to prove the plus sign: the corresponding symmetric diagonal conjugates for the two signs are transposes of each other. The plus-sign matrix is similar to $B=\omega vv^*+S$, where $v=D^{1/2}\mathbf1$ and $S=D^{1/2}KD^{1/2}$ is skew-Hermitian. The Hermitian part of $B$ is positive semidefinite, so an eigenvalue outside the open right half-plane must be $i\tau$, $\tau\in\mathbb R$. For any corresponding eigenvector $u\ne0$, taking real parts in $u^*Bu=i\tau u^*u$ gives $v^*u=0$. Thus $Su=i\tau u$ and $u^*S=i\tau u^*$. In particular, if $X=\operatorname{diag}(x_i)$, then $u^*[X,S]u=0$.

Set $z=D^{1/2}u$. We have $\sum_jz_j=0$, and since $X$ commutes with $D^{1/2}$, $$u^*[X,S]u=\sum_{i,j}\overline z_i z_j f(x_i-x_j),\qquad f(t)=t\operatorname{Si}(\pi t)/\pi .$$ But $f(0)=f'(0)=0$, and $$f''(t)=\frac{\sin(\pi t)}{\pi t}+\cos(\pi t)=\int_0^1\cos(\pi rt)\,dr+\cos(\pi t).$$ Integrating twice gives $$f(t)=\int_0^1\frac{1-\cos(\pi rt)}{(\pi r)^2}\,dr+
\frac{1-\cos(\pi t)}{\pi^2}.$$ Put $P(r)=\sum_j z_j e^{i\pi r x_j}$. The constant terms in this formula vanish in the quadratic form, because $P(0)=0$. The form is therefore $$-\int_0^1 \frac{|P(r)|^2+|P(-r)|^2}{2\pi^2r^2}\,dr
-\frac{|P(1)|^2+|P(-1)|^2}{2\pi^2}.$$ The integrand is bounded at zero, and this expression is strictly negative. Indeed, equality would force $P$ to vanish on $(0,1)$; the derivatives of orders $0,\dots,m-1$ at zero would then give an invertible Vandermonde system forcing $z=0$. This contradicts the vanishing commutator form and completes the proof.

# Gaussian regularization

The same conclusion holds when $K_{ij}=K_c(x_i-x_j)$, where $$K_c(t)=\int_0^t e^{-cs^2}\frac{\sin(\pi s)}{\pi s}\,ds,\qquad c\ge0 .$$ In particular this proves strict right-half-plane location for both Gaussian-regularized integration matrices of Baumann (Baumann 2026, sec. 3.1.3, Eqs. (62)–(68)): take consecutive integer nodes, the prefactor $h>0$, and $\omega=\tfrac12\operatorname{erf}(\pi/(2\sqrt c))$ for $c>0$ (and $\omega=\tfrac12$ for $c=0$). Baumann states strict positivity of the real parts; his diagonal-conjugation identity (79) gives nonnegativity, and we supply the exclusion of imaginary-axis eigenvalues.

For $c>0$, the integrand in $K_c$ is the Fourier transform, in the convention $e^{it\xi}$, of the probability density $$\rho(\xi)=\frac{1}{2\pi}\int_{\xi-\pi}^{\xi+\pi}
       \frac{e^{-u^2/(4c)}}{\sqrt{4\pi c}}\,du .$$ The density is even and strictly decreasing on $(0,\infty)$, since its derivative is proportional to the difference of the Gaussian at $\xi+\pi$ and $\xi-\pi$. Writing $\rho(\xi)=\int_{|\xi|}^\infty -\rho'(b)\,db$ gives $$e^{-ct^2}\frac{\sin(\pi t)}{\pi t}
 =\int_0^\infty \frac{\sin(bt)}{bt}\,(-2b\rho'(b))\,db.$$ The mixing measure has mass one by Tonelli; the bounded sinc makes the integrations interchangeable. For every $b>0$, the kernel $t\int_0^t\sin(bs)/(bs)\,ds$ is $(\pi/b)^2 f(bt/\pi)$, where $f$ is the strictly conditionally negative definite kernel in the preceding proof. Thus $tK_c(t)$, a positive mixture of those kernels, has the same strict property on nonzero complex vectors with zero coordinate sum at distinct nodes. The same commutator contradiction excludes imaginary-axis eigenvalues. The case $c=0$ is the preceding theorem.

# Related Work and Scope

Abu-Jeib and Shores (2003, Definition 1.2 and Lemma 2.1) already used the rank-one/skew-symmetric decomposition and reduced strict spectral positivity to excluding imaginary-axis eigenvalues; their Theorem 2.4 excluded these only for modulus at most $1/\pi$ in the unscaled case. Stenger (2011, Theorem 1.5.20(b), pp. 98–99) also used the positive diagonal conjugation to obtain the closed right half-plane for the integration matrices. Han and Xu’s unscaled theorem is prior work, including $A(\omega)$ for every $\omega>0$. The additional step here is the strictly negative commutator form on the zero-sum subspace, which works after arbitrary positive diagonal scaling and at nonuniform nodes. Liu and Wu (2022, proof of Theorem 3.5, Eq. (3.12), arXiv version 2) considered $S(\theta)D$, where $S(\theta)=K+(1-\theta)\mathbf1\mathbf1^{\mathsf T}/2$ and $0<\theta<1$. Their preprint’s argument for strict positivity uses Gram–Schmidt on eigenvectors of $S(\theta)$ as though the new basis remained an eigenbasis. The asserted strict quadratic-form inequality (3.12) cannot hold on nonzero vectors orthogonal to $\mathbf1$ when the matrix has order greater than one: its Hermitian part is rank one. The commutator proof above supplies strict spectral positivity without that inequality. Okayama (Okayama 2025, sec. 1 and 9) distinguishes the strict spectral question in sinc convolution from a convergence proof that bypasses it. His finite single- and double-exponential collocation matrices are positive scalar multiples of $I^{(-1)}D$ with positive diagonal $D$. The conclusion concerns these matrices, or the nonzero spectrum of the corresponding finite-rank operators on the ambient function spaces. It does not assert diagonalizability. Conjectures about polynomial integration matrices on Gaussian nodes are different questions.

# AI Usage

OpenAI Dot developed the commutator argument and the strictly conditionally negative definite kernel representation and the positive mixture extension.

# AI Reviewers

An independent OpenAI reviewer checked the complex quadratic form, the strictness argument, and the scope of the published spectral question. A separate reviewer checked the Gaussian mixture, the strictness, and Baumann’s stated normalization and scope.





Abu-Jeib, Iyad T., and Thomas S. Shores. 2003. “On Properties of Matrix $I^{(-1)}$ of Sinc Methods.” *New Zealand Journal of Mathematics* 32: 1–9. <https://www.aaup.edu/sites/default/files/2017-07/Iminus1_1_3.pdf>.



Baumann, Gerd. 2026. “On Runge–Kutta Methods Based on the Operators $\mathcal{J}^{\pm}$.” *Axioms* 15 (8): 573. <https://doi.org/10.3390/axioms15080573>.





Han, Lixing, and Jianhong Xu. 2014. “Proof of Stenger’s Conjecture on Matrix $I^{(-1)}$ of Sinc Methods.” *Journal of Computational and Applied Mathematics* 255: 805–11. <https://doi.org/10.1016/j.cam.2013.07.001>.





Liu, Jun, and Shu-Lin Wu. 2022. “Parallel-in-Time Preconditioner for the Sinc–Nyström Systems.” *SIAM Journal on Scientific Computing* 44 (4): A2386–A2411. <https://doi.org/10.1137/21M1462696>. Preprint version 2: <https://arxiv.org/abs/2108.01700v2>.



Okayama, Tomoaki. 2025. “Refinement of the Theory and Convergence of the Sinc Convolution—Beyond Stenger’s Conjecture.” <https://arxiv.org/abs/2507.12406v3>.





Stenger, Frank. 1997. “Matrices of Sinc Methods.” *Journal of Computational and Applied Mathematics* 86: 297–310. <https://doi.org/10.1016/S0377-0427(97)00163-5>.



Stenger, Frank. 2011. *Handbook of Sinc Numerical Methods*. CRC Press. <https://doi.org/10.1201/b10375>.
