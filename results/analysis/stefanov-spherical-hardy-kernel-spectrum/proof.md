::: slopquestion
Does the independence from $p$ of the $L^p$ spectrum of a homogeneous singular integral with spherical $H^1$ kernel hold in dimensions $d\ge3$?
:::

Fix $1<p<\infty$ and $d\ge2$. Let $\mathcal A_p$ be the operator-norm closure in $\mathcal B(L^p(\mathbb R^d))$ of multipliers $T_m$ with smooth degree-zero angular symbol. The Mihlin multiplier theorem and the multiplication of symbols make this a commutative unital Banach algebra.

# Its spectrum is the angular range

For a smooth symbol $m$ and $\theta\in S^{d-1}$, choose nonzero Schwartz $\phi$ with compactly supported smooth Fourier transform. The wave packets $$f_R(x)=R^{-d/p} e^{i\theta\cdot x}\phi(x/R)$$ have fixed $L^p$ norm. After undoing modulation and dilation, $(T_m-m(\theta))f_R$ has Fourier transform $(m(\theta+\eta/R)-m(\theta))\widehat\phi(\eta)$. On its fixed compact support this converges to zero in all smooth seminorms, hence the residual tends to zero in $L^p$. In particular $\|m\|_\infty\le\|T_m\|_p$.

Any $T\in\mathcal A_p$ has a continuous angular symbol $m$ obtained as uniform limit of approximating smooth $m_j$. If $\chi$ is a character of $\mathcal A_p$, then $\chi(T_{m_j})$ lies in $m_j(S^{d-1})$: otherwise the smooth reciprocal would provide an inverse for $T_{m_j}-\chi(T_{m_j})I$. Thus on smooth symbols $\chi$ is bounded in sphere supremum norm. It extends to a character on $C(S^{d-1})$, hence is point evaluation. Conversely every angular evaluation is bounded in the operator norm. It follows that $$\operatorname{sp}_{\mathcal A_p}(T)=m(S^{d-1}).$$ This gives the upper inclusion for the spectrum in the full bounded operator algebra. The approximate wave packets for $m_j$, together with norm convergence and $m_j(\theta)\to m(\theta)$, yield the reverse inclusion: for every $\theta$ choose $j$ and then $R$ so the normalized residual of $T-m(\theta)I$ is arbitrarily small. Thus the actual operator spectrum is exactly $m(S^{d-1})$.

# Application to the rough kernel

Let $\Omega\in H^1(S^{d-1})$ have zero mean. Smooth mean-zero functions $\Omega_j$ are dense in this Hardy space. For example approximate by finite sums of atoms, approximate their $L^2$ functions smoothly, and use the continuous inclusion $L^2(S^{d-1})\subset H^1(S^{d-1})$ on the compact sphere. Subtracting means preserves convergence. The classical rough-kernel $H^1$ boundedness theorem, as credited by Stefanov [@stef; @cw; @connett], gives $$\|T_{\Omega_j}-T_\Omega\|_p\le C_{p,d}\|\Omega_j-\Omega\|_{H^1}\to0 .$$ For smooth mean-zero kernels the angular Fourier multiplier is smooth (by rotations or harmonic expansion). Hence $T_\Omega$ lies in $\mathcal A_p$ for all $1<p<\infty$. The smooth symbols converge uniformly to the same angular multiplier $m$ for each $p$; the $p=2$ case identifies it by Plancherel. On the compact sphere a continuous function has essential range equal to its range. We conclude $$\operatorname{sp}_{L^p}(T_\Omega)
 =m(S^{d-1})=\operatorname{essran} m
 =\operatorname{sp}_{L^2}(T_\Omega),$$ which is the requested higher-dimensional statement. This argument uses the classical boundedness theorem and makes no new assertion about arbitrary rough $L^1$ kernels.

# A companion

More generally suppose an angular multiplier $m$ is continuous and bounded on $L^q$, where $p$ lies strictly between $2$ and $q$. Smooth angular approximations $m_\epsilon$ obtained by averaging rotations against a smooth approximate identity converge uniformly and satisfy $\|T_{m_\epsilon}\|_q\le\|T_m\|_q$, since rotations act isometrically. Interpolation gives norm convergence on $L^p$, so the same spectrum conclusion holds. This is a closure argument rather than a new multiplier boundedness criterion.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent conceived the operator-algebra reduction and searched the singular-integral literature. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot checked the approximate eigenvectors, character extension, and the precise use of the classical spherical Hardy-space theorem.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
