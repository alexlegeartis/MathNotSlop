# Full Strong Hypercontractivity on Stratified Lie Groups (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

Partial strong hypercontractivity for logarithmically subharmonic functions on a stratified Lie group implies full strong hypercontractivity with the same constants. This answers Eldredge's 2017 conjecture. The sharp two-sided Gaussian heat-kernel estimates give an integrability gain under every positive dilation time. Starting the hypercontractive evolution at an arbitrarily small positive time then allows the partial inequality to be applied finitely many times, without any density assumption.

## Original question

Nathaniel Eldredge ([Eldredge 2018](https://doi.org/10.1016/j.na.2017.11.003)) proved that the strong logarithmic Sobolev inequality is equivalent to partial strong hypercontractivity on stratified Lie groups. In [Remark 1.4 of his 2017 preprint](https://arxiv.org/pdf/1706.07517v1#page=8), he asks whether the stronger input integrability hypothesis is necessary:

> if (sHC) holds for all $f\in\mathrm{LSH}\cap L^q$ then in fact it holds for all $f\in\mathrm{LSH}\cap L^p$.

The same question appears in the second preprint version.

Let $G$ be a stratified Lie group with horizontal sub-Laplacian $\Delta$, Haar measure $m$, dilations $\delta_r$ and heat-kernel probability measure $d\mu_s=\rho_s\,dm$ for $\exp(s\Delta/4)$, where $s>0$. Write $\mathrm{LSH}$ for the positive $C^2$ functions with $\Delta\log f\geq0$, as in Definition 3.1 of [Eldredge 2018](https://doi.org/10.1016/j.na.2017.11.003). Define $D_t f=f\circ\delta_{e^{-t}}$. We use $\|\cdot\|_p$ for the $L^p(\mu_s)$ quantity, also for $p<1$.

The original partial inequality is
$$
 \|D_t f\|_q\le e^{\beta(1/p-1/q)}\|f\|_p,\qquad
 t\ge c\log(q/p),
$$
for every $0<p\le q<\infty$ and $f\in\mathrm{LSH}\cap L^q$, with fixed finite constants $c,\beta\ge0$ (equation (1.7) in [Eldredge 2018](https://doi.org/10.1016/j.na.2017.11.003)).

## Full strong hypercontractivity

**Theorem.**
If the partial inequality holds under the stated assumptions, it holds for every $f\in\mathrm{LSH}\cap L^p(\mu_s)$ with the same constants $c,\beta$.

Let $d$ denote the Carnot–Carathéodory distance and $Q$ the homogeneous dimension. Then
$d(e,\delta_r x)=r d(e,x)$ and $m(B(e,R))=R^Qm(B(e,1))$. The sharp Gaussian estimates in [Eldredge, Theorem 2.14](https://arxiv.org/pdf/1706.07517v2) give, for each $0<\varepsilon<1$,
$$
 A_\varepsilon e^{-d(e,x)^2/((1-\varepsilon)s)}
 \le\rho_s(x)\le B_\varepsilon e^{-d(e,x)^2/((1+\varepsilon)s)}
$$
with positive finite constants absorbing the ball-volume factor for fixed $s$.

### A local mean estimate.
There exist a compact neighborhood $K$ of $e$ and a constant $C$ such that every nonnegative $C^2$ subharmonic function $u$ satisfies
$$
 u(x)\le C\int_{xK}u(y)\,dm(y).
$$
For $Q>2$, take the positive fundamental solution $\Gamma$ of $-\Delta$ at $e$ (see [Folland 1975](https://doi.org/10.1007/BF02386204)). One can also obtain it directly from the heat kernel by
$\Gamma=\tfrac14\int_0^\infty \rho_v\,dv$: the integral is locally integrable by the unit mass at small $v$ and the $O(v^{-Q/2})$ bound on compact sets at large $v$. Since $\partial_v\rho_v=\Delta\rho_v/4$, integration in $v$ gives $-\Delta\Gamma=\delta_e$ in distributions. Hypoellipticity gives smoothness off $e$.

Choose $\phi\in C_c^\infty(G)$ nonnegative and equal to one near $e$. Then
$$
 -\Delta(\phi\Gamma)=\delta_e+k,\qquad
 k=-2\langle\nabla\phi,\nabla\Gamma\rangle-\Gamma\Delta\phi,
$$
where $k$ is bounded with compact support away from $e$. The horizontal vector fields are divergence free for Haar measure, as $G$ is unimodular. Pairing with $u$ yields
$$
 u(e)+\int ku\,dm=-\int\phi\Gamma\,\Delta u\,dm\le0.
$$
The pairing is valid also for $C^2$ functions by compactly supported $C^2$ approximation. This proves the local mean estimate at $e$, and left translation proves the general case. For $Q\le2$, a nontrivial stratified group is Euclidean, so the usual subharmonic mean inequality suffices. The trivial group already satisfies the conclusion because every function is constant.

### Integrability after dilation.
Fix $f\in\mathrm{LSH}\cap L^p$. By [Eldredge, Lemma 3.2 and Proposition 3.3](https://arxiv.org/pdf/1706.07517v2), $f^p$ is nonnegative subharmonic and dilations preserve $\mathrm{LSH}$. Set $R=\max_{k\in K}d(e,k)$. The lower Gaussian bound and the local mean estimate give
$$
 f(x)^p\le C A_\varepsilon^{-1}\|f\|_p^p
 \exp\left(\frac{(d(e,x)+R)^2}{(1-\varepsilon)s}\right).
$$
For each $\eta>0$, choosing $\varepsilon$ sufficiently small and absorbing the linear term in $d(e,x)$ gives
$$
 f(x)^p\le C_\eta\|f\|_p^p
       \exp\left(\frac{(1+\eta)d(e,x)^2}{s}\right).
$$
Consequently, if $t>0$ and $0<u<p e^{2t}$,
$$
 (D_t f(x))^u\rho_s(x)
 \le C'\exp\left(-\left[\frac1{1+\varepsilon}
     -(1+\eta)\frac{u}{p}e^{-2t}\right]\frac{d(e,x)^2}{s}\right).
$$
Both $\varepsilon$ and $\eta$ can be chosen sufficiently small that the bracket is positive. Polynomial ball-volume growth makes the right side integrable. Thus
$$
 D_t f\in L^u(\mu_s)\quad\text{for }t>0,\quad 0<u<p e^{2t}.
$$
No claim at the endpoint $u=p e^{2t}$ is needed.

### A necessary bound on the time constant.
On a nontrivial stratified group, let $\ell$ be a unit real linear coordinate on the first stratum, composed with the logarithm map. It is an additive character, $\ell\circ\delta_r=r\ell$, and $\Delta(g\circ\ell)=g''\circ\ell$. The heat measure therefore projects under $\ell$ to the centered Gaussian of variance $s/2$. For $a\in\mathbb R$, the function $f_a=\exp(a\ell)$ belongs to $\mathrm{LSH}$ and to every $L^u$. Its norms are
$$
 \|f_a\|_p=e^{sa^2p/4},\qquad \|D_t f_a\|_q=e^{sa^2q e^{-2t}/4}.
$$
Applying the partial inequality with $q>p$ at $t=c\log(q/p)$ and letting $|a|\to\infty$ yields
$q(p/q)^{2c}\le p$. Hence $c\ge1/2$.

### Iteration with a positive starting time.
Fix $0<p<q$ and $T=c\log(q/p)>0$. For any $t_0>0$, the case $p=q$ of the partial inequality already gives $\|D_{t_0}f\|_p\le\|f\|_p$ without an extra integrability assumption.

Choose a finite partition $0=\tau_0<\tau_1<\cdots<\tau_N=T$ with increments $h_j=\tau_{j+1}-\tau_j<2ct_0$. Put
$$
 t_j=t_0+\tau_j,\qquad p_j=p e^{\tau_j/c}.
$$
Then $p_0=p$, $p_N=q$, and
$$
 p_{j+1}=p e^{(\tau_j+h_j)/c}
 <p e^{2\tau_j+2t_0}=p e^{2t_j},
$$
since $c\ge1/2$. The strict integrability range show that $D_{t_j}f\in\mathrm{LSH}\cap L^{p_{j+1}}$. Therefore the original partial inequality is applicable to this input at exponents $p_j,p_{j+1}$ and time $h_j=c\log(p_{j+1}/p_j)$:
$$
 \|D_{t_{j+1}}f\|_{p_{j+1}}
 \le e^{\beta(1/p_j-1/p_{j+1})}\|D_{t_j}f\|_{p_j}.
$$
Multiplying these inequalities telescopes the exponential factors and gives
$$
 \|D_{t_0+T}f\|_q\le e^{\beta(1/p-1/q)}\|f\|_p.
$$
The right side is independent of $t_0$. By continuity of $f$ and Fatou's lemma as $t_0\downarrow0$, the estimate holds at $T$ itself. At any $t>T$ apply the original equal-exponent contraction to $D_T f\in\mathrm{LSH}\cap L^q$. The case $p=q$ already holds by hypothesis. This completes the proof for all positive exponents.
$\square$

## Related Work

Graczyk, Kemp, Loeb and Żak ([2010](https://doi.org/10.1016/j.jfa.2009.08.014)) studied strong hypercontractivity for log-subharmonic functions for Gaussian and other Euclidean measures. Graczyk, Kemp and Loeb ([2015, Theorem 1.17 and §3.2](https://doi.org/10.4153/CJM-2015-015-8)) obtained a full inequality under additional exponential subadditivity and subhomogeneity hypotheses. Their proof already uses a pointwise growth bound, iterated partial estimates and a limiting power regularization. Eldredge's Remark 1.4 explains why those hypotheses and the required constants do not initially give the full inequality for Heisenberg-type groups. The present argument uses the sharp *strict* integrability range and an arbitrarily small positive initial time to permit iteration at the original constants.

The holomorphic case on complex stratified Lie groups was previously addressed by Eldredge, Gross and Saloff-Coste ([2018](https://doi.org/10.1090/tran/7200)), using density of holomorphic polynomials. Here no holomorphic or polynomial-density assumption is made. We do not assert density of $\mathrm{LSH}\cap L^q$ in $\mathrm{LSH}\cap L^p$, nor unconditional existence or sharpness of the logarithmic Sobolev inequality on arbitrary stratified groups.

Chatzakou, Kassymov and Ruzhansky ([2024](https://arxiv.org/abs/2106.15652v2)) prove related logarithmic Sobolev inequalities using a Gaussian measure on the first stratum, rather than the heat-kernel measure here. De Pablo, Lee, Quirós and Ruiz-Cases ([2026](https://arxiv.org/abs/2602.19650v2)) use strong hypercontractivity in a different sense for gradual smoothing of Lévy-type evolutions. Neither scope is the same as the conditional dilation inequality in this note.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot reviewer checked the original question, the mathematical argument, the relevant prior work and the stated scope.
