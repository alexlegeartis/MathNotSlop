> Does the strict inequality $C_p>1$ hold for every $1\le p<\infty$ when $\alpha>n/2$? What is the sharp constant in the intermediate range $n/2-s<\alpha\le n/2$?
>
> [Original question](https://files.ele-math.com/articles/mia-23-32.pdf#page=4)

# Setting and sharp threshold

By the scaling of the extension kernel it suffices to set its height to one. Let $n\ge1$, $0<s<1$, $\alpha\ge0$, and $1\le p<\infty$. Write $$P u=k*u,\quad k(x)=c_{n,s}(1+|x|^2)^{-n/2-s},\quad
 \int k=1,\quad w_\alpha(x)=(1+|x|^2)^{-\alpha}.$$ The sharp constant $C_p$ in the source is defined by $$\int w_\alpha|Pu|^p\le C_p\int w_\alpha|u|^p.
 \tag{1}$$ It may be infinite. Theorem 1 of (Musina and Nazarov 2020) identifies the finite ranges: $\alpha\le n/2+s$ when $p=1$ and $\alpha<n/2+sp$ when $p>1$. We prove $$\boxed{C_p=1\quad\Longleftrightarrow\quad
 \alpha=0\ \ \text{or}\ \ 0<\alpha\le n/2-s .}
 \tag{2}$$ For $\alpha=0$ this is ordinary probability convolution. The contractive estimate for $0<\alpha\le n/2-s$ is their Theorem 2(i); we use it directly. Also $C_p\ge1$ throughout: apply $P$ to an indicator of a cube of side $R$ centered at $(R^2,0,\ldots,0)$. The weight is asymptotically constant over the cube, and at points of the cube a distance $\sqrt R$ from its boundary, $Pu\ge\int_{|z|\le\sqrt R}k(z)\,dz\to1$. That inner cube has relative volume tending to one. This proves the claimed lower bound, including the endpoints.

# Vanishing deficit and local variation

Suppose $\alpha>0$ and $\alpha>n/2-s$. Choose $\chi\in C_c^\infty(\mathbb R^n)$ such that $0\le\chi\le1$, equal to one on the unit ball and zero outside the ball of radius two. Set $u_R(x)=\chi(x/R)$. Because $k$ is even, $$\begin{aligned}|Pu_R(x)-u_R(x)| &
 \le\tfrac12\int k(z)|u_R(x+z)+u_R(x-z)-2u_R(x)|\,dz
 \\ &\le C\int k(z)\min(|z|^2/R^2,1)\,dz
 =O(R^{-2s})\end{aligned}$$ uniformly in $x$, by splitting at $|z|=R$. For $|x|>4R$ there is the additional bound $Pu_R(x)\le CR^n|x|^{-n-2s}$. Integrate the uniform bound on the ball of radius $4R$ and the latter estimate on its complement. Polar coordinates give $$E_R:=\int w_\alpha|Pu_R-u_R|
 \le
 \begin{cases}
 O(R^{n-2\alpha-2s})&\alpha<n/2,\\
 O(R^{-2s}\log(2R))&\alpha=n/2,\\
 O(R^{-2s})&\alpha>n/2.
 \end{cases}$$ Hence $E_R\to0$. As $u_R,Pu_R$ lie in $[0,1]$, their absolute $p$-mass deficit $$\left|D_R(0)\right|
 =\left|\int w_\alpha((Pu_R)^p-u_R^p)\right|\le pE_R$$ tends to zero.

On the other hand $Pw_\alpha(0)<w_\alpha(0)$ since $\alpha>0$ and $k$ is everywhere positive. Both sides are continuous. Choose a smooth nonzero compactly supported function $-1\le g\le0$ in a ball on which $Pw_\alpha-w_\alpha<0$. Fubini gives $$A=\int w_\alpha(Pg-g)=\int (Pw_\alpha-w_\alpha)g>0.$$ For all large $R$, $u_R=1$ on the support of $g$. If $0\le t\le1/2$, both $u_R+tg$ and its image under $P$ lie in $[0,1]$. Define their signed $p$-mass deficit $$D_R(t)=\int w_\alpha[(Pu_R+tPg)^p-(u_R+tg)^p].$$ Both $u_R$ and $Pu_R$ tend pointwise to one. The integrable bound $pt\,w_\alpha(|Pg|+|g|)$ allows dominated convergence, yielding $$D_R(t)-D_R(0)\longrightarrow
 D(t):=\int w_\alpha[(1+tPg)^p-(1+tg)^p].$$ Here $D(0)=0$ and $D'(0)=pA>0$, again by domination. Fix $t>0$ sufficiently small that $D(t)>0$. For large $R$, $D_R(t)>0$, which violates (1) with constant one by a smooth nonnegative compactly supported input. Thus $C_p>1$ for every such $\alpha$ and every finite $p$, proving (2).

# Effective characterization of the actual constants

Let $v=w_\alpha^{1/p}$, $Tf=vP(f/v)$, and $N=\|T\|_{p\to p}=C_p^{1/p}$. Its strictly positive kernel is $$t(x,y)=k(x-y)v(x)/v(y).$$ We give explicit convergent upper and lower intervals for $N$ throughout the finite range for $p>1$ and the strict finite range $\alpha<n/2+s$ for $p=1$, in particular all intermediate exponents.

We first control the part $T_L$ of $T$ with displacement $|x-y|>L\ge3$. For $0\le\gamma<n/2+s$ put $$\delta_\gamma=\tfrac12\min(2s,n+2s-2\gamma)>0,\quad
 F_\gamma(L)=\sup_y\frac{\int_{|x-y|>L}k(x-y)w_\gamma(x)\,dx}{w_\gamma(y)} .$$ Then $F_\gamma(L)\le C_\gamma L^{-\delta_\gamma}$, where an explicit constant is $$C_\gamma=c_{n,s}|S^{n-1}|
 \left[\frac{4^\gamma}{2s}+2^{n+2s+\gamma}(3/2)^{\delta_\gamma}
 \left(\frac1n+\frac1\eta\right)\right],\qquad
 \eta=\max(n-2\gamma,0)+\delta_\gamma .$$ Indeed, on $|x|\ge|y|/2$ the weight ratio is at most $4^\gamma$, and the ordinary kernel tail is bounded by $c_{n,s}|S^{n-1}| L^{-2s}/(2s)$. On the remaining set put $r=|y|>2L/3\ge2$; the kernel is at most $c_{n,s}2^{n+2s}r^{-n-2s}$, the inverse weight at most $2^\gamma r^{2\gamma}$, and the integral of $w_\gamma$ over $|x|<r/2$ at most $|S^{n-1}|(1/n+1/\eta)r^\eta$, by radial integration. Combining powers gives $r^{-\delta_\gamma}$.

For $p=1$ this directly gives $\|T_L\|\le e(L):=C_\alpha L^{-\delta_\alpha}$. For $p>1$ choose $\alpha=\beta+\gamma$, $\beta,\gamma\ge0$, with $\beta<s(p-1)$ and $\gamma<n/2+s$; such a split exists under the strict finite-range condition. Set $q_0=\beta/(p-1)<s$ and $k_L=k1_{\{|z|>L\}}$. Hölder's inequality gives $$|k_L*u(x)|^p
 \le\left(\int k_L(x-y)|u(y)|^p w_\beta(y)\,dy\right)
 \left(\int k_L(x-y)w_\beta(y)^{-1/(p-1)}\,dy\right)^{p-1}.$$ Using $1+|x-z|^2\le2(1+|x|^2)(1+|z|^2)$ and $|z|>L\ge3$, the second integral is bounded by $$(1+|x|^2)^{q_0}C_0 L^{-2s+2q_0},
 \qquad C_0=\frac{2^{2q_0}c_{n,s}|S^{n-1}|}{2s-2q_0}.$$ Integrating with $w_\alpha$ and applying the preceding column bound for $\gamma$ proves $$\|T_L\|\le e(L):=(C_\gamma C_0^{p-1})^{1/p}
 L^{-(\delta_\gamma+2s(p-1)-2\beta)/p}\longrightarrow0.
 \tag{3}$$

Put $T^L=T-T_L$. For $d>2L$, shift the partition into cubes of side $d$ by $\tau\in[0,d)^n$. A point is good if its distance from its cube boundary exceeds $L$. At good points in a cube $B$, $T^Lf=T^L(1_Bf)$. Fix $R>2L$ and $Q=[-R-d,R+d]^n$. If $B$ meets the ball of radius $R$, it is contained in $Q$ and the local positive-kernel operator norm is at most $M_Q=\|1_QT1_Q\|$. If $B$ avoids that ball, the gradient bound $|\nabla\log v(z)|\le2\alpha/(p|z|)$ along segments with displacement at most $L$ bounds the ratio $v(x)/v(y)$ by $$b=\exp(2\alpha L/[p(R-L)]).$$ Thus the other local norms are at most $b$ by unweighted convolution domination. Summing the integrals on good sets of the cubes yields $\int_{\rm good}|T^Lf|^p\le\max(b,M_Q)^p\|f\|_p^p$. Averaging over uniform $\tau$, each point is good with probability $q=(1-2L/d)^n$. Together with (3), this proves $$\boxed{M_Q\le N\le e(L)+q^{-1/p}\max(b,M_Q).}
 \tag{4}$$ Taking $d=L^2$, $R=L^2+2L$ makes the interval width tend to zero since $b\to1$, $q\to1$, $e(L)\to0$ and $N\ge1$.

On $Q\times Q$ the kernel is continuous. Approximation by its sampled values on equal subcubes of volume $h^n$ gives an operator whose norm is exactly the finite $\ell_p$ matrix norm $\|(h^n t(x_i,x_j))_{ij}\|$, by cell averaging and Jensen; equality is attained on cellwise constant inputs. Its error in operator norm is at most $|Q|$ times the maximum kernel variation on those product cells. The latter is explicitly bounded by derivatives on the compact box. Finite matrix norms can be enclosed by finite sphere nets and the elementary Lipschitz bound. Thus (4) gives certified values of $C_p=N^p$ to arbitrary accuracy (for computable parameters or given real-parameter oracles), rather than only a lower approximation. This answers the intermediate-value question in an effective sense, not a closed special-function formula. The original source also gives its exact $p=1$ supremum formula, equation (5); we make no tail assertion (3) at $\alpha=n/2+s$ when $p=1$.

# The unique extremizer for $1<p<\infty$ in the noncontractive finite range

The operator $T$ is a compact perturbation of $P$ on unweighted $L^p$. In $T-P$ first discard $|x-y|>L$ with norm error bounded by (3) plus the ordinary kernel tail. On $|x-y|\le L$, outside the product of two balls of radius $R>2L$ the ratio $v(x)/v(y)$ differs from one by at most $\exp(2\alpha L/[p(R-2L)])-1$, so this part has norm tending to zero. On the compact product the bounded measurable kernel can be approximated in mixed norm $L_x^p L_y^{p'}$ by finite sums of rectangular indicator tensors. Hölder gives the corresponding finite-rank operator-norm approximation. Thus $K:=T-P$ is compact.

For the norm-attainment argument write $p'=p/(p-1)$ and choose a nonnegative norming sequence $f_j$ of unit $L^p$ norm. Let $$g_j=(Tf_j)^{p-1}/\|Tf_j\|_p^{p-1},\qquad h_j=T^*g_j,\qquad
 F_j=(h_j/\|h_j\|_{p'})^{p'-1}.$$ These are nonnegative, $\|g_j\|_{p'}=\|F_j\|_p=1$, and $\|h_j\|_{p'}\to N$ because $\langle f_j,h_j\rangle=\|Tf_j\|_p\to N$ and $\|h_j\|_{p'}\le N$. Also $\|TF_j\|_p\ge\langle TF_j,g_j\rangle=\|h_j\|_{p'}$. Pass to subsequences $g_j\rightharpoonup g$, $F_j\rightharpoonup F$. For each fixed $y$, $t(\cdot,y)\in L^p$ by kernel decay, so $h_j(y)\to T^*g(y)$ and $F_j$ converge pointwise to a function agreeing a.e. with $F$ by local uniform integrability. For each fixed $x$, $t(x,\cdot)\in L^{p'}$, using exactly $\alpha<n/2+sp$, so $TF_j(x)\to TF(x)$. The Brezis--Lieb lemma (Brézis and Lieb 1983) now applies to both sequences. Since $K(F_j-F)\to0$ in norm and $P$ is a contraction, $$N^p\le N^p\|F\|_p^p+1-\|F\|_p^p.$$ As $N>1$, $\|F\|_p=1$, and the same decomposition yields $\|TF\|_p=N$.

For two nonnegative normalized extremizers $f,g$, put $H=(f^p+g^p)^{1/p}$. Vector Minkowski gives $[(Tf)^p+(Tg)^p]^{1/p}\le TH$ pointwise. Since $\|H\|_p^p=2$, the integrated $p$th powers are equal. The strict convexity of $\ell_p^2$ and the strictly positive kernel then force $(f(y),g(y))$ to be proportional to a fixed vector a.e. (apply the equality case at any point with equality). Normalization gives $f=g$.

The usual first variation of the $p$-norm at this maximizer gives the equation $$T^*((Tf)^{p-1})=C_p f^{p-1},\qquad \|f\|_p=1,
 \tag{5}$$ which implies $f>0$ a.e.; uniqueness and rotational invariance imply radiality. Conversely any strictly positive normalized $f$ solving (5) with $\lambda$ in place of $C_p$ gives the exact value $\lambda=C_p$: pointwise Hölder yields $$|Tu|^p\le(Tf)^{p-1}T(|u|^p/f^{p-1}).$$ Integrate and use the proposed equation with Tonelli to bound $\|Tu\|_p^p\le\lambda\|u\|_p^p$, with equality at $u=f$. Thus the positive normalized equation determines the unique extremizer and value. The original weighted extremizer is $f/v$.

# Related Work

We use the original authors' boundedness theorem, contractive upper estimate, and $p=1$ formula; the strict variation above and the effective characterization address their Remark 1. The compactness and positive-operator arguments use standard analytic tools. No earlier exact resolution of the all-$p$ conjecture was identified in the checked literature and archives; absolute priority is not asserted.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot independently developed the cutoff null-deficit argument, the compact perturbation and positive-extremizer proof, and the certified finite-compression bounds, and drafted this note. Primary-source definitions and related literature were checked. No Lean formalization is claimed. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI Dot review checked the exact primary statement, the cutoff and local variation for all finite p, the quantitative displacement tails, compact perturbation, optimizer existence and strict uniqueness, and certified grid compression. The mathematical review passed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-brezislieb1983 .csl-entry}
Brézis, Haïm, and Elliott H. Lieb. 1983. "A Relation Between Pointwise Convergence of Functions and Convergence of Functionals." *Proceedings of the American Mathematical Society* 88: 486--90. <https://doi.org/10.1090/S0002-9939-1983-0699419-3>.
:::

::: {#ref-musinanazarov2020 .csl-entry}
Musina, Roberta, and Alexander I. Nazarov. 2020. "A Weighted Estimate for Generalized Harmonic Extensions." *Mathematical Inequalities & Applications* 23: 419--24. <https://doi.org/10.7153/mia-2020-23-32>.
:::
:::
