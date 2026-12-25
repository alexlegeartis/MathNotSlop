# Two sharp constants in higher-order critical Sobolev embeddings (2018)

Alexey Kravatskiy · 25 December 2026  
Research led by OpenAI Dot. Part of [SLOP](https://mathnotslop.github.io/overview/).

## Original questions and statement

Itai Shafrir and Daniel Spector, *Best constants for two families of higher order critical Sobolev embeddings*, Nonlinear Analysis 177 (2018), Part B, 753–769, [doi:10.1016/j.na.2018.04.027](https://doi.org/10.1016/j.na.2018.04.027), [arXiv:1804.07025v1](https://arxiv.org/pdf/1804.07025v1).

Use $N\ge2$, $\omega=|\mathbb S^{N-1}|$, and the source's conventions
$$\gamma(m)=\frac{\pi^{N/2}2^m\Gamma(m/2)}{\Gamma((N-m)/2)},\qquad
|\nabla^k|x|^s|^2=\lambda_N^{s,k}|x|^{2(s-k)}.$$
Here $\nabla^k$ is the complete ordered derivative tensor with Euclidean norm and $(-\Delta)^{m/2}$ has multiplier $(2\pi|\xi|)^m$.

For $1\le k<N$, let $D_k=\nabla^k(-\Delta)^{(N-k)/2}$ and $c_k=[\gamma(N-k)\sqrt{\lambda_N^{k-N,k}}]^{-1}$. Source Theorem 1.1 proves $\|u\|_\infty\le c_k\|D_ku\|_1$ for $u\in C_c^\infty$, with sharpness when $N-k$ is even. [Question 1, p. 3](https://arxiv.org/pdf/1804.07025v1#page=3):

> Is the constant in (1.10) optimal when $N-k$ is odd?

Let $D_0=(-\Delta)^{N/2}$ and use the exact Stein–Weiss norm $\|f\|_{H^1}=\int\sqrt{|f|^2+|Rf|^2}$ with $R=\nabla I_1$. BMO is equipped with its dual seminorm. Source Proposition 1.5 proves $|u|_{\rm BMO}\le c_1\|D_0u\|_{\mathcal M_b}$ in its BMO/finite-measure setting, where $c_1=((N-1)\gamma(N-1))^{-1}$. [Question 2, p. 6](https://arxiv.org/pdf/1804.07025v1#page=6):

> Is the constant in (1.24) optimal?

**Theorem.** Both answers are yes. The best constant in (1.10) is $c_k$ for every $1\le k<N$. Equality in (1.24) holds at $K(x)=\log(1/|x|)/(2^{N-1}\pi^{N/2}\Gamma(N/2))$.

## Scale-window energy law

Choose a radial $\phi\in C_c^\infty(\mathbb R^N)$, $0\le\phi\le1$, equal to one on $B_1$, zero outside $B_2$. Set $u_L(x)=\int_0^L\phi(e^s x)\,ds$. Then $u_L\in C_c^\infty$, $\|u_L\|_\infty=u_L(0)=L$.

For $0\le k<N$, write $b_k(z,\theta)=e^{Nz}D_k\phi(e^z\theta)$ and $A_k(\theta)=\int_{\mathbb R}b_k(z,\theta)\,dz$. Bounded smoothness of $D_k\phi$ follows by Fourier inversion. For even $N-k$ the result is compactly supported; otherwise write $N-k=2m+1$ and use the off-support half-Laplacian kernel
$$(-\Delta)^{1/2}\phi(x)=-C_N\int\phi(y)|x-y|^{-N-1}\,dy\qquad (|x|>4).$$
The remaining $k+2m=N-1$ derivatives give $D_k\phi=O(|x|^{-2N})$ there. Thus $\int(1+|z|)|b_k(z,\theta)|\,dz$ is uniformly bounded in $\theta$.

The homogeneous order-$N$ scaling identity and polar integration give
$$D_ku_L(e^w\theta)=e^{-Nw}\int_w^{w+L}b_k(z,\theta)\,dz,\quad
\|D_ku_L\|_1=\int_{\mathbb S^{N-1}}\int_{\mathbb R}\left|\int_w^{w+L}b_k(z,\theta)\,dz\right|dw\,d\theta.$$
For each $\theta$, the $L^1(dw)$ distance between the inner window integral and $A_k(\theta)\mathbf1_{[-L,0]}(w)$ is at most
$$\int |b_k(z,\theta)|\,|[z-L,z]\triangle[-L,0]|\,dz\le 2\int|z||b_k(z,\theta)|\,dz.$$
Integrating the reverse triangle inequality yields
$$\|D_ku_L\|_1=L\int_{\mathbb S^{N-1}}|A_k(\theta)|\,d\theta+O(1).\tag{1}$$

## Sharpness for all parities

For $k\ge1$, let
$$V_{a,b}(x)=\int_{-a}^b[\phi(e^s x)-\mathbf1_{\{s<0\}}]\,ds.$$
For $x\ne0$, translating the scale variable gives convergence to $\log(1/|x|)+C_\phi$ as $a,b\to\infty$, with absolute bound $|\log|x||+\log2$. On each compact annulus, uniform convergence follows from the near-zero and far-tail bounds:
$$D_kV_{a,b}(x)\longrightarrow |x|^{-N}A_k(x/|x|).$$
For a compactly supported smooth test tensor $\psi$, $D_k^*\psi$ is smooth, bounded, and either compactly supported or $O(|x|^{-2N})$. Its components integrate to zero by the multiplier at the origin. Pairing with $V_{a,b}$ and using dominated convergence therefore identifies the limit with $D_k\log(1/|x|)$ distributionally on the annulus.

Source Lemma 2.1 gives $(-\Delta)^{m/2}\log(1/|x|)=(\gamma(m)/\omega)|x|^{-m}$ for every real $0<m<N$. Put $m=N-k$ and apply the tensor derivative identity to see
$$|A_k(\theta)|=(\gamma(N-k)/\omega)\sqrt{\lambda_N^{k-N,k}}.$$
Equation (1) now yields $\|D_ku_L\|_1=L/c_k+O(1)$. Together with $\|u_L\|_\infty=L$, this proves sharpness by the published upper bound, including the odd cases.

## Sharp Hardy-dual BMO constant

Set $f_L=D_0u_L$. The radial integrable function $D_0\phi$ has integral zero by its Fourier multiplier at the origin. Hence $A_0(\theta)=0$ by radiality, and (1) gives $\|f_L\|_1=O(1)$. Fourier multipliers give $Rf_L=D_1u_L$; both functions are integrable. Thus $f_L\in H^1$ and
$$\|f_L\|_{H^1}=\|D_1u_L\|_1+O(\|f_L\|_1)=L/c_1+O(1)$$
using $|Rf_L|\le\sqrt{|f_L|^2+|Rf_L|^2}\le |Rf_L|+|f_L|$.

Corollary 2.1 of the original paper proves $D_0K=\delta_0$. The logarithm is in BMO: on balls $B(a,r)$ with $|a|\ge2r$ use its bounded gradient on the ball, and otherwise compare with $\log(1/r)$ and integrate $|\log(|x|/r)|$ on $B(0,3r)$. For every fixed $L$, boundedness of $f_L$ near zero and its decay $O(|x|^{-2N})$ or compact support at infinity justify the absolute pairing. Self-adjointness and the distribution identity yield
$$\int Kf_L=\langle D_0K,u_L\rangle=u_L(0)=L.$$
The exact Hardy-dual BMO seminorm therefore satisfies $|K|_{\rm BMO}\ge\lim_{L\to\infty}L/\|f_L\|_{H^1}=c_1$. Proposition 1.5 supplies the reverse bound since $\|D_0K\|_{\mathcal M_b}=1$.

## Related Work

The upper inequalities, even-parity sharpness and distribution identities are due to Shafrir–Spector. Their paper relates to Shafrir's earlier critical Sobolev embedding result ([doi:10.1007/s11118-018-9695-5](https://doi.org/10.1007/s11118-018-9695-5)). The argument here concerns the residual odd-parity sharpness and the specific Hardy-dual BMO normalization. It does not assert equivalent sharp results for other BMO norms, or settle additional fractional Adams questions. Searches of the catalogue, Left to Solve, and subsequent literature yielded no exact earlier resolution of these two residual questions.

## AI Usage

OpenAI Dot identified and checked the primary questions, developed the scale-window proof, and prepared this note.

## AI Reviewers

An independent OpenAI Dot review checked the exact equations, distributional constants, scale-window $L^1$ estimate, odd derivative tail, and BMO pairing. No formal proof or external referee is claimed.

