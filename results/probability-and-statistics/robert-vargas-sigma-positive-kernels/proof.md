# The questions

A kernel is of sigma-positive type if it is a sum of continuous, nonnegative, positive-semidefinite kernels (the sum may be infinite on the diagonal). In [Example 2.3](https://arxiv.org/pdf/0807.1030#page=6) of Robert and Vargas (Robert and Vargas 2010), the open question is whether the stationary kernel $\log_+(R/|x-y|)$ in dimension three is of this type. Berestycki and Powell again record the question in Remark 3.25 of their 2024 lecture notes (Berestycki and Powell 2024). Separately, [Section 2.1](https://arxiv.org/pdf/0807.1030#page=4) of Robert and Vargas asks whether nonnegativity and positive definiteness of a tempered distribution imply sigma-positivity. We use the definitions in that paper, permitting nonstationary summands in the converse question.



**Theorem 1**. *For every $R>0$ the stationary kernel $\log_+(R/|x-y|)$ on $\mathbb R^3$ is of sigma-positive type, with smooth radial stationary summands.*



By scaling take $R=1$ and write $f(x)=\log_+(1/|x|)$. With the Fourier convention $\widehat f(k)=\int e^{-ik\cdot x}f(x)\,dx$, the radial transform (at $t=|k|>0$) is $$\widehat f(t)=\frac{4\pi}{t^3}(\operatorname{Si}(t)-\sin t),\qquad
\widehat f(0)=4\pi/9.$$ This follows by radial integration by parts; here $\operatorname{Si}(t)=\int_0^t\sin u/u\,du$. Positivity is the known observation in (Robert and Vargas 2010): on $(0,\pi]$, the difference has strictly positive derivative $(\sin t-t\cos t)/t$. On $[\pi,2\pi]$ the sine is nonpositive and the sine integral positive (pair its first positive half-period with its smaller negative half-period). For $t\ge 2\pi$, integrating the sine-integral tail by parts gives $\operatorname{Si}(t)\ge \pi/2-2/t>1$. In particular, eventually $2/t^3\le\widehat f(t)\le34/t^3$.

Suppose that $g=f-\sum_{i<j}q_i$ is strictly positive for $0<|x|<1$ and $\widehat g$ is strictly positive everywhere, with the $q_i$ smooth radial nonnegative positive-definite functions supported in the closed unit ball. These conditions hold initially. Since the finitely many subtractions are smooth and compactly supported, eventually $$t^{-3}\le\widehat g(t)\le40t^{-3}.$$ Also $g(r)=\log(1/r)-O(1)$ near zero and $g(r)\sim1-r$ as $r\uparrow1$, since the subtractions vanish to all orders on the unit sphere. In particular $0\le g\le f$ almost everywhere. Choose a radial nonnegative smooth bump $\psi$ supported in the radius-$1/2$ ball, of integral one. Set $\phi=\psi*\widetilde\psi$, where $\widetilde\psi(x)=\psi(-x)$. Thus $\phi$ is smooth, nonnegative, of integral one, supported in the unit ball, with $0\le\widehat\phi\le1$. For $\epsilon>0$ set $\phi_\epsilon(x)=\epsilon^{-3}\phi(x/\epsilon)$ and $$Q_\epsilon(x)=(g*\phi_\epsilon)((1+\epsilon)x).$$ It is smooth, nonnegative, positive definite and supported in the unit ball. Its Fourier transform is $(1+\epsilon)^{-3}\widehat g(k/(1+\epsilon))\widehat\phi(\epsilon k/(1+\epsilon))$. For all sufficiently large $|k|$ and $\epsilon<1$, the tail bounds give $\widehat Q_\epsilon/\widehat g\le40$. On the remaining compact set uniform convergence of the Fourier transform and strict positivity give a ratio at most two for small $\epsilon$.

We also have $Q_\epsilon\le 6g$ for $0<r<1$ and sufficiently small $\epsilon$. Near zero, if $r>2\epsilon$, the convolution is bounded above by $\log(1/r)+\log2$, since the integration points have distance at least $r/2$. If $r\le2\epsilon$, rescaling the convolution and integrating the logarithmic singularity against the bounded compactly supported bump shows that it is at most $\log(1/\epsilon)+C\le\log(1/r)+C+\log2$ with an absolute constant. In both cases the ratio to $g$ is at most two near zero. Near one the integration points have distance at least $(1+\epsilon)r-\epsilon=r-\epsilon(1-r)$; choosing $r$ sufficiently close to one gives $Q_\epsilon\le3(1-r)$ and $g\ge(1-r)/2$. On any remaining compact radial interval uniform convergence to $g$ gives ratio at most two.

Finally take $\epsilon$ small enough that $Q_\epsilon\ge g/2$ on $[1/(j+2),1-1/(j+2)]$. Set $q_j=Q_\epsilon/100$. Both residuals $g-q_j$ and $\widehat g-\widehat q_j$ are strictly positive on their respective domains, and on the chosen radial band the spatial residual is at most $(199/200)g$. The induction therefore works indefinitely. For each $0<r<1$ the residual tends to zero because all sufficiently late bands contain $r$. Outside the ball the sum is zero. At zero, positive definiteness gives $q_j(0)\ge q_j(r)$ for every $r$, so the sum at zero is at least $\log(1/r)$ for arbitrarily small $r$. This proves the first theorem, including the infinite diagonal.

# Failure of the general converse



**Theorem 2**. *There exists an even, nonnegative, integrable function $f$ on $\mathbb R$, smooth off zero and of strictly positive Fourier transform, such that $f(x-y)$ is not a sum of continuous nonnegative positive-semidefinite kernels, even with equality almost everywhere.*



Fix $0<\alpha<1$ and $f_0(x)=|x|^{-\alpha}e^{-|x|}$. Its Fourier transform is $$2\Gamma(1-\alpha)(1+k^2)^{-(1-\alpha)/2}
\cos\big((1-\alpha)\arctan k\big)
\asymp (1+|k|)^{\alpha-1},$$ with strict positive lower comparison constant. Let $r_j=2^{-j}$ and $\ell_j=r_j\epsilon 2^{-j/\alpha}$, $j\ge1$, with $\epsilon>0$ sufficiently small that the intervals centered at $\pm r_j$ of radius $\ell_j$ are pairwise disjoint. Choose $\chi\in C_c^\infty(-1,1)$ with $0\le\chi\le1$, equal to one on $[-1/2,1/2]$, and put $$h_j(x)=f_0(x)\chi((x-r_j)/\ell_j),\qquad
f=f_0-\sum_{j\ge1}(h_j(x)+h_j(-x)).$$ It is nonnegative and integrable, smooth off zero, and vanishes on open intervals $J_j$ around $r_j$ tending to zero. Uniform bounds on the first two derivatives of $r_j^\alpha h_j(r_j+\ell_j u)$ hold because $\ell_j/r_j$ is small. Thus integrating by parts twice, or using the $L^1$ bound at small frequencies, gives $$|\widehat h_j(k)|\le C r_j^{-\alpha}\ell_j(1+|k|\ell_j)^{-2}.$$ Since $\ell_j<1$, multiplying by $(1+|k|)^{1-\alpha}$ bounds this by $C(\ell_j/r_j)^\alpha=C\epsilon^\alpha2^{-j}$. The reflected terms obey the same bound. The sum converges in $L^1$ and transform space, so choosing $\epsilon$ small yields $\widehat f\ge \widehat f_0/2>0$. In particular $f$ is positive definite as a tempered distribution.

Suppose $f(x-y)=\sum_i K_i(x,y)$ almost everywhere, with each $K_i$ continuous, nonnegative and positive semidefinite. On each open strip $x-y\in J_j$ every $K_i$ vanishes almost everywhere by nonnegativity and everywhere by continuity. Taking $j\to\infty$ forces $K_i(x,x)=0$ for every $x$. Positive semidefiniteness implies $|K_i(x,y)|^2\le K_i(x,x)K_i(y,y)=0$. This would make $f$ zero almost everywhere, contrary to its strictly positive Fourier transform. The converse fails in the general distributional formulation, even allowing nonstationary summands. We make no claim of such a counterexample within the narrower log-correlated class with bounded continuous remainder.

# AI Usage

The OpenAI Dot research agent derived both constructions, checked the original questions and prepared the arguments. The manuscript was prepared by OpenAI Dot.

# AI Reviewers

An independent coordinating OpenAI Dot review checked the Fourier positivity, uniform residual bounds, induction, hole-dominance estimate and diagonal obstruction, and the scope of the original questions. This is AI review, not human peer review or proof-assistant verification.





Berestycki, Nathanael, and Ellen Powell. 2024. “Gaussian Free Field and Liouville Quantum Gravity.” <https://homepage.univie.ac.at/nathanael.berestycki/wp-content/uploads/2024/04/master.pdf>.





Robert, Raoul, and Vincent Vargas. 2010. “Gaussian Multiplicative Chaos Revisited.” *Annals of Probability* 38 (2): 605–31. <https://doi.org/10.1214/09-AOP490>.




