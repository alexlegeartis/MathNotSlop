# The question and the obstruction

For iid copies of a nonconstant real variable $X$ of finite variance, write $D_n$ for the relative entropy of the sum against the Gaussian of the same mean and variance. This is unchanged by standardization. Yu (Yu 2009, Theorem 1 and discussion, p. 271) proved that $(-1)^k\Delta^kD_n\ge0$ for all $k\ge0$ and $n\ge1$ for gamma and inverse Gaussian inputs. He asks:

> *How generally this complete monotonicity holds is left as an open problem.*

The following answers the question of a universal extension in the negative; it does not classify the laws with the property. By the Hausdorff moment theorem (Hausdorff 1921), complete monotonicity would give $D_n=\int_0^1 u^{n-1}\,d\mu(u)$ for a positive finite measure. Cauchy–Schwarz would then imply $D_{n+1}^2\le D_nD_{n+2}$.



**Theorem 1**. *For every sufficiently small $\varepsilon>0$ there is an even analytic positive density $f_\varepsilon$ of variance one with $\|(-\log f_\varepsilon)''-1\|_\infty=O(\sqrt\varepsilon)$ such that $$D_1D_3-D_2^2=-2\varepsilon^9+O(\varepsilon^{10}).$$ In fact, for each fixed $j\ge1$ the same difference at $j,j+1,j+2$ is $-2\varepsilon^{5j+4}(1+O_j(\varepsilon))$. Separately, an infinitely divisible law can also violate the three-sample inequality.*



# A periodic modulation of a Gaussian

Set $R^2=\varepsilon^{-1/2}$ and let $\phi_R$ be the centered Gaussian density with variance $R^2$. Before standardization use the density $$f(x)=Z^{-1}\phi_R(x)(1+\varepsilon w(x)),\qquad
 w(x)=2\cos x+2\cos(2x).$$ Here $Z=1+2\varepsilon(e^{-R^2/2}+e^{-2R^2})$. The variance $s^2$ satisfies $s^2/R^2=1+O(\varepsilon R^2e^{-R^2/2})$ by differentiating the Gaussian characteristic function twice. Since $\|(\log(1+\varepsilon w))''\|_\infty=O(\varepsilon)$, the standardized density $s f(sx)$ has the claimed log-curvature.

Write $q_n$ for the density of $n^{-1/2}\sum_{i=1}^n X_i$ under $f$. If $n$ independent centered Gaussians of variance $R^2$ have normalized sum $y$, their conditional mean vector is $(y/\sqrt n)\mathbf1$ and their conditional covariance is $R^2(I-\mathbf1\mathbf1^\top/n)$. Expanding the Fourier polynomial mode by mode therefore gives $$\frac{q_n(y)}{\phi_R(y)}
 =Z^{-n}\!\sum_{k\in\{0,\pm1,\pm2\}^n}\!
  \varepsilon^{\#\{i:k_i\ne0\}}
  \exp\!\left(-\frac{R^2}{2}\sum_i(k_i-\bar k)^2\right)
  e^{i\sqrt n\,\bar k y}.$$ The constant tuples give $1+\varepsilon^n w(\sqrt n y)$ before normalization. Every nonconstant tuple has $\sum(k_i-\bar k)^2=n^{-1}\sum_{i<j}(k_i-k_j)^2\ge(n-1)/n\ge1/2$: separating indices of the smallest value from the others produces at least $n-1$ distinct pairs. For $n=1$ all tuples are constant. Consequently, for each fixed $n$, uniformly in $y$, $$q_n(y)/\phi_R(y)=1+\varepsilon^n w(\sqrt n y)+O_n(e^{-R^2/4}).$$

Let $\operatorname{av}$ denote normalized circle average and $\Phi(b)=\operatorname{av}(1+bw)\log(1+bw)$. On a fixed compact subinterval of $(0,\infty)$ the function $u\log u$ is Lipschitz. The Gaussian average of $(1+bw(\sqrt n y))\log(1+bw(\sqrt n y))$ differs from its circle average by $O(e^{-nR^2/2})$: the nonzero Fourier coefficients are bounded uniformly for $|b|\le1/8$ and receive the multipliers $e^{-nR^2k^2/2}$. Replacing $\phi_R$ by the matching Gaussian $\phi_s$ subtracts the Gaussian divergence $(s^2/R^2-1-\log(s^2/R^2))/2$. It follows that $$D_n=\Phi(\varepsilon^n)+O_n(e^{-R^2/4}).$$ The averages of $w,w^2,w^3$ are $0,4,6$, respectively. For the cubic, the only frequency triples summing to zero are the permutations of $(1,1,-2)$ and of its negative. Hence $$\Phi(b)=2b^2-b^3+O(b^4).$$ The quadratic terms cancel in the determinant. The first surviving term is the cubic term from $D_j$ times the quadratic term from $D_{j+2}$, namely $-2\varepsilon^{5j+4}$. This proves the claimed finite block of strict inequalities.

# An infinitely divisible example

Let $a,L>0$ and take $X=2\pi I+Y$ with $$I\sim\mathrm{Poisson}(L),\qquad Y=G+\pi P,\quad
 G\sim N(0,2a),\qquad P\sim\mathrm{Poisson}(3a/2)$$ independent. The law of $X$ is infinitely divisible. Put $\varepsilon=e^{-4a}$ and $b=\varepsilon^n$. The sum $V$ of $n$ copies of $Y$, reduced modulo $2\pi$, has density relative to uniform circle measure $$v_n(x)=\sum_{k\in\mathbb Z}b^{j_k}e^{ikx},
 \qquad j_k=(k^2+3\,\mathbf1_{\{k\ \mathrm{odd}\}})/4 .$$ This follows from the Gaussian and Poisson characteristic functions. The modes $k=\pm1,\pm2$ have $j_k=1$ and every remaining nonconstant mode has $j_k\ge3$. Thus $v_n=1+bw+O(b^3)$ uniformly, the remainder has mean zero, and $\operatorname{av}v_n\log v_n=2b^2-b^3+O(b^4)$.

It remains to transfer this circle calculation to the real-line sample sum. Write $V=2\pi J+T$ with integral $J$ and $0\le T<2\pi$. Let $I_n\sim\mathrm{Poisson}(nL)$ be independent. The entropy identity on the disjoint cells of length $2\pi$ reads $$h(2\pi I_n+V)=h(T)+H(I_n+J\mid T).$$ Here $h$ denotes differential entropy and $H$ discrete entropy. Conditioning also on $J$ gives the lower bound $H(I_n)$ for the last term. An independent uniform dither on a unit interval and the Gaussian maximum-entropy bound give $$H(I_n+J\mid T)\le H(I_n+J)
 \le \tfrac12\log\!\big(2\pi e(nL+\operatorname{Var}J+1/12)\big).$$ For fixed $n,a$, $\operatorname{Var}J<\infty$ whereas $H(I_n)=\frac12\log(2\pi e nL)+o(1)$ as $L\to\infty$ by the Poisson entropy asymptotic (Adell, Lekuona, and Yu 2010). The Gaussian of matching variance has variance $(2\pi)^2nL+\operatorname{Var}V$. Subtracting the entropies shows that $D_n\to\log(2\pi)-h(T)=\operatorname{av}v_n\log v_n$. First fix $\varepsilon$ small enough to make the limiting determinant negative, then take $L$ large. This proves the remaining assertion of Theorem <a href="#thm" data-reference-type="ref" data-reference="thm">1</a>.

# Related Work

Ordinary monotonicity of entropy under normalized convolution holds for all iid summands under the usual finiteness conditions (Artstein et al. 2004); the determinant obstruction does not contradict it or show that the ordinary second difference is negative. The parameter here is the number of iid summands, not the heat-flow time in $X+\sqrt{t}Z$. Counterexamples for higher heat-time derivatives of Shannon entropy are known (Gu and Sellke 2026; Zou et al. 2026); in particular, two Fourier frequencies under a Gaussian envelope have already been used for that distinct question (Zou et al. 2026). For iid convolution, the transfer above instead raises each surviving Fourier amplitude to the power $n$. The two examples in Theorem <a href="#thm" data-reference-type="ref" data-reference="thm">1</a> concern separate distribution classes.

# AI Usage

OpenAI Dot developed the sample-size Fourier construction, the three-deficit obstruction and its infinitely divisible variant, checked prior work and drafted the proof.

# AI Reviewers

An independent OpenAI Dot review checked Yu’s formulation, the conditional Gaussian covariance, the circle moments and the sign of the entropy determinant in the strongly log-concave example. A further independent check verified the circle exponents, the discrete entropy bounds and the variance matching in the infinitely divisible example. No human or proof-assistant verification is claimed.





Adell, J. A., A. Lekuona, and Yaming Yu. 2010. “Sharp Bounds on the Entropy of the Poisson Law and Related Quantities.” *IEEE Transactions on Information Theory* 56: 2299–2306. <https://doi.org/10.1109/TIT.2010.2044057>.





Artstein, Shiri, Keith M. Ball, Franck Barthe, and Assaf Naor. 2004. “Solution of Shannon’s Problem on the Monotonicity of Entropy.” *Journal of the American Mathematical Society* 17: 975–82. <https://doi.org/10.1090/S0894-0347-04-00459-X>.





Gu, Yuzhou, and Mark Sellke. 2026. “A Counterexample to the Gaussian Completely Monotone Conjecture.” arXiv:2605.11656.





Hausdorff, Felix. 1921. “Summationsmethoden Und Momentfolgen. i.” *Mathematische Zeitschrift* 9: 74–109. <https://doi.org/10.1007/BF01378337>.





Yu, Yaming. 2009. “Complete Monotonicity of the Entropy in the Central Limit Theorem for Gamma and Inverse Gaussian Distributions.” *Statistics & Probability Letters* 79 (2): 270–74. <https://doi.org/10.1016/j.spl.2008.08.008>.





Zou, Jiayang, Luyao Fan, Jiayang Gao, and Jia Wang. 2026. “An Explicit Family of Log-Concave Counterexamples to the Gaussian Completely Monotone Conjecture.” arXiv:2608.30275.




