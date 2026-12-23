#### Original questions.

Coroianu and Costarelli (Coroianu and Costarelli 2024, sec. 5) conjectured that the uniform saturation orders of the classical and Kantorovich sigmoid operators are $$O(n^{1-\alpha})\ (1<\alpha<2),\qquad
 O(n^{-1}\log n)\ (\alpha=2),\qquad
 O(n^{-1})\ (\alpha>2).$$ Here $\alpha$ denotes the tail exponent of the *activation*, as in their §2 and §3, not an independently specified kernel exponent. They also asked for the subcritical inverse results at $1<\alpha\le2$ and for the Lipschitz endpoint $\nu=1$ when $\alpha>2$. We give the corrected saturation laws and settle these inverse questions.

#### Definitions.

Fix $I=[a,b]$, $a<b$. Let $\sigma$ be a nondecreasing $C^2$ sigmoid with $\sigma(-t)=1-\sigma(t)$, concave on $[0,\infty)$, and $\sigma(-t)=O(t^{-\alpha})$ as $t\to\infty$, for $\alpha>1$. Put $\phi(t)=(\sigma(t+1)-\sigma(t-1))/2$. The operators $F_n$ and $K_n$ are the normalized averages with weights $\phi(nx-k)$ of, respectively, $f(k/n)$ on $\lceil na\rceil\le k\le\lfloor nb\rfloor$ and $n\int_{k/n}^{(k+1)/n}f$ on $\lceil na\rceil\le k<\lfloor nb\rfloor$. For $K_n$ take $\sigma(1)<1$, ensuring $\phi(2)>0$ and that its denominator is nonzero throughout $I$ for large $n$. Define the periodic first moment and the truncated second-moment scale $$\mu(t)=\sum_{j\in\mathbb Z}(j-t)\phi(t-j),\qquad
 M_n=\lfloor nb\rfloor-\lceil na\rceil+1,\qquad
 \rho_n=n^{-2}\sum_{h=1}^{M_n}h^2\phi(h).$$ A saturation rate $r_n$ means that error $o(r_n)$ forces $f$ to be constant, while error $O(r_n)$ is attained by a nonconstant $f$.



**Theorem 1**. *For either operator and every $\alpha>1$, the general uniform modulus estimate is $O(\omega(f,1/n))$, and the scale $1/n$ is sharp for this estimate. For $0<\nu<1$, error $O(n^{-\nu})$ is equivalent to $f\in\operatorname{Lip}_\nu(I)$.*

*The saturation rate of $K_n$ is $n^{-1}$, and error $O(n^{-1})$ is equivalent to Lipschitz continuity. For $F_n$ the same conclusions hold if $\mu\not\equiv0$. If $\mu\equiv0$, its saturation rate is $\rho_n$; every nonconstant continuous $f$ has error at least $c_f\rho_n$ eventually, and every $C^{1,1}$ function with $f'(a)=f'(b)=0$ attains error $O(\rho_n)$. The implication from $O(n^{-1})$ error to Lipschitz continuity fails in this case. When the kernel has finite second moment, the $O(n^{-2})$ class in the zero-moment case is precisely $C^{1,1}$ with those two endpoint conditions.*



#### Tail, direct estimate, and subcritical inverse.

Convexity on the negative axis gives $\sigma'(-t)\le 2\sigma(-t/2)/t$, and symmetry gives the other tail. Thus $\phi,\phi'=O(|t|^{-\alpha-1})$. Their uniform discrete zeroth and first absolute moments are finite, and $\mu$ is $C^1$. The partition of unity follows by telescoping, and each denominator is bounded below by $\phi(1)$, or $\phi(2)$ for $K_n$. The modulus inequality $\omega(f,u/n)\le (1+u)\omega(f,1/n)$ gives the direct estimate (add one to allow the cell average). For $f(x)=x$, the first displacement moment at the left endpoint is bounded below independently of $n$: if $\lceil na\rceil-na$ exceeds a small fixed $\tau>0$, use the first node, and otherwise use the next, with $\phi(1+\tau)>0$. This gives sharpness; the cell average also moves an extra half-step to the right.

For the converse below the endpoint, the quotient derivative as in (Coroianu and Costarelli 2024, Theorem 7), subtracting $f(x)$ times the derivative of the constant, gives $\|(T_nf)'\|_\infty\le Cn\omega(f,1/n)$ for $T_n=F_n,K_n$. The proven tail supplies all moments used in this estimate. Thus $\omega(f,\delta)\le2\|T_nf-f\|_\infty+C\delta n\omega(f,1/n)$. For $O(n^{-\nu})$ error, take $n=A^{j-1}$, $\delta=A^{-j}$ with integer $A$ large enough that $CA^{\nu-1}<1/2$. Division by $\delta^\nu$ gives a bounded forcing term plus at most half the preceding normalized modulus. This proves the claimed inverse.

#### First-order converses.

For each $g\in C_c^\infty(a,b)$, omitted kernel mass on its support is $O(n^{-\alpha})=o(n^{-1})$. Removing the denominator there, the even kernel with finite first moment gives uniformly in $k$ $$\int \phi(nx-k)g(x)\,dx=n^{-1}[g(k/n)+o(n^{-1})].$$ Consequently $\int K_nf\,g=\sum_k\int_{k/n}^{(k+1)/n}f(u)g(k/n)\,du+o(n^{-1})$. Expanding $g(k/n)$ about $u$ and averaging the displacement within each cell shows $n\int(K_nf-f)g\to-\tfrac12\int fg'$. An $O(n^{-1})$ error bounds the distributional derivative on $L^1$ tests, hence $f$ is Lipschitz. An $o(n^{-1})$ error forces $f'=0$.

For the classical operator put $S_n^\theta=n^{-1}\sum_{i\in\mathbb Z}(fg)((i+\theta)/n)$, with $fg$ extended by zero. Write $E_n=\|F_nf-f\|_\infty$ and $J=\int fg'$. Reversing the grid sums on $F_n f$, the coefficient at input $k/n$, before division by $n$, is $\sum_j\phi(\theta-j)g((k+\theta-j)/n)=g(k/n)-\mu(\theta)g'(k/n)/n+o(n^{-1})$. The Taylor remainder is uniform in $k,\theta$ by the uniformly vanishing first-moment tails. Therefore $$S_n^\theta=S_n^0-\mu(\theta)J/n+O(E_n\|g\|_1)+o(n^{-1}),$$ where the approximation term is bounded by $E_n(\|g\|_1+o(1))$. Average $\theta$ and subtract to replace $S_n^0$ by $\int fg$, at the price of doubling that error, since $\int_0^1\mu=0$. Comparing the resulting formulas by $S_{qn}^\theta=q^{-1}\sum_{j=0}^{q-1}S_n^{(\theta+j)/q}$ bounds $$\left|\left[\mu(\theta)-\sum_{j=0}^{q-1}\mu((\theta+j)/q)\right]J\right|
 \le 2(q+1)\|g\|_1\limsup_n nE_n .$$ If all bracketed terms vanished, Fourier coefficients would satisfy $c_k=q c_{qk}$ for all integers $q\ge2$; since $\mu$ is $C^1$, $q c_{qk}\to0$ for $k\ne0$. Its mean is zero, so this would imply $\mu\equiv0$. A fixed nonzero bracket now gives the Lipschitz inverse and the saturation conclusion just as for $K_n$.

#### Zero first moment: upper estimate.

For $C^{1,1}$ data with both endpoint derivatives zero, the Taylor remainder contributes $O(\rho_n)$: by monotonicity of $\phi$, the phase-shifted sum of squared displacements up to $n(b-a)+2$ is bounded by a constant times $\sum_{h\le M_n}h^2\phi(h)$. The affine part on the full lattice has zero error. For the missing part up to that cutoff, the absolute displacement is at least $n\operatorname{dist}(x,\{a,b\})$, and $|f'(x)|\le \operatorname{Lip}(f')\operatorname{dist}(x,\{a,b\})$; this reduces its contribution to the same quadratic estimate. For the remaining tail pair displacements $h-\theta,-h-\theta$, $0\le\theta<1$, with $h>N=\lceil n(b-a)\rceil+2$. Monotonicity and telescoping give signed first moment at most $$\sum_{h>N}\bigl[h(\phi(h-1)-\phi(h+1))+2\phi(h-1)\bigr]
 =O\left(N\phi(N-1)+\sum_{h\ge N-1}\phi(h)\right)=O(n^{-\alpha}).$$ Shifting the cutoff by at most two bins preserves the preceding squared-moment bound. After division by $n$, the distant-tail term is $o(n^{-2})$ and $\rho_n\ge \phi(1)n^{-2}$.

#### Zero first moment: matching lower estimate.

On the $M=M_n$ consecutive grid points the symmetric weight Laplacian $B$ has weights $\phi(i-j)$. If $y_i=f(i/n)$, then $(By)_i$ is the corresponding error times a denominator at most one. Thus $\langle y,By\rangle\le M\|f\|_\infty E_n$. We claim its gap is at least $c M^{-2}\sum_{h\le M} h^2\phi(h)$. Reflect $y$ onto the cycle of length $2M$, repeating both endpoints. The distance between any two copies of $i,j$ on the cycle is at least $|i-j|$, so its energy for weights given by $\phi$ of circular distance is at most four times the line energy. The centered squared norm doubles.

At frequency $\pi/M\le\theta\le\pi$, the cycle eigenvalue is at least $\sum_{h\le M}\phi(h)(1-\cos h\theta)$. The prefix sum without weights is at least $cL\min(1,L^2\theta^2)$ up to $L\le M$: use the quadratic cosine bound for $L\theta\le1$, a prefix of length of order $1/\theta$ for $1<L\theta\le2\pi$ (or the first term for $\theta\ge1$), and the geometric sum bound $\pi/\theta$ for $L\theta>2\pi$. This is at least $cM^{-2}\sum_{h\le L}h^2$. Summation by parts with nonincreasing $\phi$ proves the gap claim. For nonconstant continuous $f$, the centered squared norm of the grid samples is eventually bounded below by $c_fM$. Substitution into the energy comparison proves the claimed saturation lower bound.

#### The exceptional endpoint classes.

With finite second moment the test calculation for $F_n$ at phase zero extends to second order. The first moment is zero by symmetry, the omitted mass is $o(n^{-2})$ uniformly on the test support, and uniform Taylor expansion gives coefficient $g(k/n)+\tfrac{1}{2n^2}(\sum_j j^2\phi(j))g''(k/n)+o(n^{-2})$. The quadrature term $S_n^0$ cancels. Error $O(n^{-2})$ therefore bounds $f''$ on $L^1$ tests. Its continuous representative is $C^{1,1}$, and the strictly positive one-sided endpoint first moments, with $O(n^{-2})$ Taylor remainders, force both endpoint derivatives to vanish. The previously proved upper estimate gives sufficiency.

In contrast, choose a smooth cutoff $\chi$ supported inside $I$, equal to one near an interior $x_0$, and let $f(x)=\chi(x)t\log|t|$, $t=x-x_0$, with value zero at $t=0$. This is not Lipschitz. Set $f_h=\chi\,t\log(t^2+h^2)/2$. Direct differentiation gives $\|f_h-f\|_\infty=O(h)$, $\|f_h''\|_\infty=O(h^{-1})$, $\|f_h'\|_\infty=O(1+|\log h|)$, and $\|f_h'-f_H'\|_\infty=O(1+\log(H/h))$ for $0<h\le H\le1$. For displacement $s$ use the Taylor estimate on $f_h$ if $|s|\le h$, and on $f_H$ with $H=|s|$ if $h<|s|\le1$; larger $s$ uses the uniform bounds. This gives $$|f(x+s)-f(x)-sf_h'(x)|
 \le C h(1+|s|/h)\log(2+|s|/h).$$ At $h=1/n$ the weighted sum is $O(n^{-1})$ because the uniform first logarithmic moment is finite. On an interior subinterval containing the support of $\chi$, the full-lattice affine term vanishes, and truncation of its first moment costs $O(n^{-\alpha}\log n)=o(n^{-1})$. Outside that subinterval, only samples at a distance bounded away from zero can contribute, and error is $O(n^{-\alpha})$. This proves the failure of the original endpoint implication for every admissible zero-moment kernel.

#### Examples and priority.

For probit $\sigma$, $\widehat\phi(\xi)=(\sin\xi/\xi)e^{-\xi^2/2}$ has simple lattice zeros, so $\mu\ne0$. Taking $\sigma'$ to be the convolution of the uniform density on $[-1/2,1/2]$ and a smooth even unimodal density gives double lattice zeros and $\mu=0$. These assertions follow by unfolding the Fourier coefficients of the periodic first moment. A density proportional to $(1+t^2)^{-(\alpha+1)/2}$ yields $\phi(t)\asymp|t|^{-\alpha-1}$, giving exceptional rates $n^{-\alpha}$, $n^{-2}\log n$, or $n^{-2}$ according to whether $\alpha<2$, $=2$, or $>2$. Thus the activation exponent alone does not determine the saturation law of $F_n$. The $t^{-1}$ activation in (Coroianu and Costarelli 2024, Eq. 7) demonstrates a phenomenon outside the stipulated $\alpha>1$ class, and the difference of powers in their Eqs. 12–13 for exponent below one tends to zero; its stated uniform positive lower bound cannot apply. This does not deny the logarithmic behavior for a kernel with the displayed heavier tail.

Costarelli’s revised preprint (Costarelli 2026, Corollary 5.4 and Theorem 5.6) establishes related second-order conclusions under faster decay and higher Fourier cancellation. It is prior work in that regime. The classification here imposes only the stated first-moment cancellation where needed and includes the divergent second-moment cases. Whole-line Kantorovich inverse and saturation results appear in (Costarelli and Vinti 2019). We make no claim about an entire Zygmund saturation class or about training deep models.

# AI Usage

OpenAI Dot developed the tail correction, phase and weak inverse arguments, and sharp truncated-moment comparison, checked related work, and drafted this note.

# AI Reviewers

A separate OpenAI Dot reviewer checked the proofs, original hypotheses, and latest-source scope. No experiments or formal verification were used.





Coroianu, Lucian, and Danilo Costarelli. 2024. “Best Approximation and Inverse Results for Neural Network Operators.” *Results in Mathematics* 79: 193. <https://doi.org/10.1007/s00025-024-02222-3>.





Costarelli, Danilo. 2026. “Saturation Theorems for Neural Network Operators by Solving Elliptic and Hyperbolic PDEs with Analytical and Semi-Analytical Inverse Problems.” arXiv:2505.07526v2. <https://arxiv.org/abs/2505.07526v2>.





Costarelli, Danilo, and Gianluca Vinti. 2019. “Inverse Results of Approximation and the Saturation Order for the Sampling Kantorovich Series.” *Journal of Approximation Theory*. <https://www.sciencedirect.com/science/article/pii/S0021904519300243>.




