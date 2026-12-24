# The questions

For $S_k f(x)=\sup_{\|\xi\|=1}|D_\xi^k f(x)|$, denote the best constant in $$\|S_kf\|_p\le A_{n,k,p,d}
 \|\Delta^nf\|_p^{k/(2n)}\|f\|_p^{1-k/(2n)}$$ on $\mathbb R^d$ (or the flat torus) by $A_{n,k,p,d}$. Ditzian (Ditzian 2000, Remark 4.2(c), p. 21) asks whether these constants can exceed the $L^\infty$ constant for some finite $p$, and whether the $p=2$ constants equal one for all admissible $n,k$. At $n=k=1$ the $L^\infty$ constant is $\sqrt2$ by Timofeev (Timofeev 1985), as stated in Ditzian’s equation (2.3).

**Theorem 1**. *For $d\ge3$ and $n=k=1$, on both domains, $$\sqrt d\le A_{1,1,1,d}\le2\mathbb E\|Z\|\le2\sqrt d,
 \qquad Z\sim N(0,I_d).$$ For every fixed $1<p<3/2$, $A_{1,1,p,d}>\sqrt2$ for all sufficiently large $d$. Finally, $A_{n,k,2,d}=1$ for every $n\ge1$ and $1\le k<2n$.*

# A Newtonian potential witness

Let $\omega$ be the surface area of the unit sphere, and for $d\ge3$ let $f=(|x|^{2-d}-1)_+$. Radial integration gives $$\|f\|_1=\frac{\omega(d-2)}{2d},\qquad
 \|\nabla f\|_1=\omega(d-2).$$ Distributionally, $$\Delta f=(d-2)(\mathcal H^{d-1}|_{S^{d-1}}-\omega\delta_0),
 \quad \|\Delta f\|_{\rm TV}=2\omega(d-2).$$ The first term is the jump in the radial derivative at radius one and the second is the fundamental-solution mass at zero. Convolving with nonnegative compactly supported smooth approximate identities preserves the upper bound on this total variation as an $L^1$ norm and converges in $W^{1,1}$. Since $S_1 f=|\nabla f|$ for real $f$, the resulting smooth test functions approach the quotient $$\frac{\|\nabla f\|_1}{\|f\|_1^{1/2}\|\Delta f\|_{\rm TV}^{1/2}}=\sqrt d.$$ The quotient is invariant under spatial rescaling. Rescale a compactly supported mollification into one period cell and periodically extend it to get the same bound on the torus. For $d=2$, the logarithmic bump $(-\log|x|)_+$ gives quotient $\sqrt2$.

For the upper estimate use the heat semigroup $P_t=e^{t\Delta}$. The Euclidean heat kernel and its periodization give $$\|\nabla P_tg\|_1\le\frac{\mathbb E\|Z\|}{\sqrt{2t}}\|g\|_1.$$ For smooth $f$, $\nabla f=\nabla P_t f-\int_0^t\nabla P_s\Delta f\,ds$. Optimize the resulting bound at $t=\|f\|_1/(2\|\Delta f\|_1)$; this gives $2\mathbb E\|Z\|\sqrt{\|f\|_1\|\Delta f\|_1}$. Approximation proves the stated bound for distributional Laplacians in $L^1$; the zero denominator case follows directly from harmonicity. Thus the local supremum, unlike the fixed-direction estimate, incurs dimension growth.

# A strict witness for interior exponents

Use $f(x)=\exp(-|x|^2/2)$. With $R=\|N(0,I_d/p)\|$, the square of its quotient is $$\frac{(\mathbb ER^p)^{2/p}}{(\mathbb E|R^2-d|^p)^{1/p}}.$$ For fixed $p>1$, chi-square moment convergence gives $R^2/d\to1/p$ in every finite $L^s$, so the above tends to $1/(p-1)$. This is strictly larger than $2$ for $p<3/2$. Smooth compact cutoffs approximate the Gaussian and both derivatives in the required norms, permitting the same torus construction.

# All Hilbert-space constants

The rank-one tensor $\xi^{\otimes k}$ has Hilbert–Schmidt norm one, whence $S_k^2\le\|D^k f\|_{\rm HS}^2$. By Plancherel and Hölder on the Fourier measure, $$\int\|D^k f\|_{\rm HS}^2
 =\int |\zeta|^{2k}|\widehat f(\zeta)|^2\,d\zeta
 \le\left(\int |\zeta|^{4n}|\widehat f|^2\right)^{k/(2n)}
 \left(\int|\widehat f|^2\right)^{1-k/(2n)}.$$ On the torus replace integrals by sums. A single real cosine of a nonzero torus frequency has equality (the direction of the frequency realizes the local supremum). In Euclidean space use a cosine times a real smooth cutoff $\chi(x/L)$, with $L\to\infty$. Terms containing derivatives of the cutoff are lower order in $L^{d/2}$, and the oscillatory averages of squared sine and cosine coincide. The quotient tends to one, proving sharpness. This covers the full range asked for in Remark 4.2(c).

# Scope and prior work

Timofeev and Ditzian supply the known infinity and fixed-direction estimates, and the original paper notes the $L^2$ result for $k\le n$. We do not claim conjectures A, B, C, or the sharp $L^1$ constant.

# AI Usage

OpenAI Dot developed the Newtonian-potential, high-dimensional Gaussian and tensor proof and screened the literature.

# AI Reviewers

Independent OpenAI review checked the primary scope, distributional and heat identities, Gaussian limit and sharp $L^2$ proof.

## References

Ditzian, Z. 2000. “Remarks, Questions and Conjectures on Landau–Kolmogorov-Type Inequalities.” *Mathematical Inequalities and Applications* 3 (1): 15–24. <https://doi.org/10.7153/mia-03-02>.

Timofeev, V. G. 1985. “Landau Inequality for Functions of Several Variables.” *Matematicheskie Zametki* 37: 676–89.

