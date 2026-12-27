::: slopquestion
What is the long-time center-of-mass limit, is the Gaussian scaling inferred from simulations valid, and what is the exact diffusion coefficient in the source's one-hole class? We address the Gaussian and coefficient question discussed in Sections III.D and V.
:::

Consider the exact one-dimensional process of [@antalkrapivsky2007]: $L\ge2$ particles at distinct integer sites, nearest-neighbor hops to unoccupied sites constrained to global span $S=L$. A departure from an old site has rate $1$, one from a site not yet departed has rate $r\in(0,1]$; a site becomes old forever after its first departure. Let $X_t$ be the center of mass and $N(t)$ the number of ever-occupied sites. Start in the finite source-like state: a fresh right extreme has just been occupied from a packed cluster, with other particles and underlying previously visited interval old, and visited interval length at least $L+1$. This includes the source bipedal initialization (Eq. (31), $N=0$); the left reflection or an all-old packed initial state works likewise.

# Theorem {#theorem .unnumbered}

Define $$\delta=\frac{(L-1)(1-r)}{L[2+(L-1)r]},\qquad \gamma=1-\delta .$$ Then $0\le\delta<1/2$, and $$\big(T^{-1/2}(X_{Tt}-X_0)\big)_{t\ge0}
 \ \Longrightarrow\ (\sqrt2/L)(Y_t)_{t\ge0},                    \label{eq:limit}$$ where $Y$ is the classical doubly perturbed Brownian motion solving $$Y_t=B_t+\delta S_t+\delta I_t,\qquad
 S_t=\sup_{u\le t}Y_u,\quad I_t=\inf_{u\le t}Y_u,$$ and $B$ is standard Brownian motion from zero. The functional convergence is in the usual Skorokhod topology with continuous limit. For every fixed $r<1$, the one-time law $Y_1$ is not Gaussian; for $r=1$ it is standard normal. Second moments converge after scaling. In the convention ${\rm Var}(X_t)\sim2D_L(r)t$, $$\begin{aligned}
 D_L(r)&=\frac{1+2\delta J_\gamma}{L^2},&
 J_\gamma&=\int_0^\infty xH_\gamma(x)\,dx,                       \label{eq:D}\\
 H_\gamma(x)&=\frac{\Gamma(2\gamma)}{\Gamma(\gamma)^2}
 (\sinh x)^\gamma
 \int_0^\infty\frac{(\sinh u)^{\gamma-1}}{(\sinh(x+u))^{2\gamma}}du. \label{eq:H}
\end{aligned}$$ In particular the coefficient exceeds $L^{-2}$ for $r<1$. The source's predicted mean range amplitude is exact: $$\mathbb E N(t)\sim\frac2L\frac{\Gamma(\gamma)}{\Gamma(\gamma+1/2)}\sqrt t. \label{eq:range}$$

# 1. Exact episode compression {#exact-episode-compression .unnumbered}

With span $L$, the cluster is packed (span $L-1$) or has one hole in $L+1$ consecutive sites. There are exactly two allowed hops, one in each direction; each changes the center by $1/L$ in magnitude. If all occupied sites are old, the wait is exponential of rate $2$ and the two directions are equiprobable. A new right record site is reached only by an outward hop from a packed cluster. Until its fresh particle first departs, the remaining $L-1$ particles occupy $L-1$ of the $L$ sites immediately to its left. Those sites have been visited and are old; no concurrent new site can be reached. The missing-site coordinate $h$ ranges over $0,\ldots,L-1$, starts at $L-1$, and makes nearest-neighbor moves of rate $1$. At $h=0$ the fresh particle can depart outward, rate $r$; at $h=L-1$ it can depart inward, rate $r$. Absorption time has an exponential tail, since absorption within a fixed number of moves has a uniform positive probability and holding rates are bounded below. For outward probability $p_h$, the interior equations make $p_h$ affine in $h$, with $$(1+r)p_0=r+p_1,\qquad (1+r)p_{L-1}=p_{L-2}.$$ Thus $p_{L-1}=1/[2+(L-1)r]$, the probability already appearing in the source. Compress the entire fresh episode, including the terminal departure, to one step. Inward absorption has net center displacement $-1/L$ and outward absorption $+1$: in the latter case the old particles' position sum increases by $L-1$ and the fresh particle advances one. The conditional mean is $\delta$. Reflection gives mean $-\delta$ at a left episode. Within an episode the center remains a bounded distance from its starting center, regardless of duration.

# 2. Martingale and physical clock {#martingale-and-physical-clock .unnumbered}

At completed compressed steps $j$ let $Z_j=X_{\tau_j}-X_0$, and $C_j^\pm$ count completed right and left fresh episodes. Each new site starts exactly one corresponding episode. It can be entered only at a compressed endpoint, with at most one currently pending episode and one initially present. Also any record particle lies within distance $L$ of the center. Comparing the physical visited endpoints and running center extrema therefore gives, uniformly in $j$, $$C_j^+-C_j^-=\overline Z_j+\underline Z_j+O(1),\qquad
 C_j^++C_j^-\le\overline Z_j-\underline Z_j+O(1),$$ where bars denote running maximum and minimum; errors are deterministic constants for the fixed finite initialization. The conditional means just derived make $M_j=Z_j-\delta(C_j^+-C_j^-)$ a bounded-increment martingale, and hence $$Z_j=M_j+\delta(\overline Z_j+\underline Z_j)+O(1),\qquad
 \max_{j\le n}|Z_j|\le\frac{\max_{j\le n}|M_j|+O(1)}{1-2\delta}.$$ By Doob's inequality its squared maximum has expectation $O(n)$. Thus completed fresh counts are $O_{\mathbb P}(\sqrt n)$. Except on these steps the conditional martingale variance is exactly $L^{-2}$, on fresh steps it is uniformly bounded. The predictable quadratic variation divided by $n$ converges uniformly on compact rescaled time intervals to $t/L^2$; bounded increments give Lindeberg. The martingale functional central limit theorem yields $n^{-1/2}M_{\lfloor nt\rfloor}\Rightarrow B_t/L$.

For each continuous driving path $b$, the map $z\mapsto b+\delta(\sup_{\le\cdot}z+\inf_{\le\cdot}z)$ is a contraction of factor $2\delta<1$ on every finite interval in supremum norm. The unique solution depends Lipschitz-continuously on the driver with constant $1/(1-2\delta)$. It is causal, homogeneous, and commutes with time rescaling and sign reflection. The embedded extrema relation, linearly interpolated and divided by $\sqrt n$, has a uniformly vanishing error. Therefore $n^{-1/2}Z_{\lfloor nt\rfloor}\Rightarrow Y_t/L$. An ordinary step has mean duration $1/2$, and fresh episodes have a fixed finite mean $d_f$ and uniformly bounded conditional second moments. Subtracting these conditional means gives $$\tau_j=j/2+(d_f-1/2)(C_j^++C_j^-)+D_j$$ with a martingale $D_j$ of uniformly bounded conditional variance. Its maximum to $n$ is $O_{\mathbb P}(\sqrt n)$, as are the counts. Thus the rescaled clock converges uniformly in probability to $t/2$. The inverse clock converges to $2t$; bounded motion inside an incomplete step disappears under scaling. Brownian scaling and uniqueness give $Y_{2t}\stackrel d=\sqrt2Y_t$, proving the functional limit.

For moment convergence the bounded martingale increments give $\mathbb E\max_{j\le n}|M_j|^4=O(n^2)$, and the same bound holds for $Z$. Each physical hop has rate at most $2$ in total. The number of hops by $T$ is dominated by ${\rm Poisson}(2T)$ through thinning, and dominates the compressed count. On the event of at most $\lceil4T\rceil$ hops use the deterministic-index maximum moment; otherwise the displacement is at most the hop count divided by $L$, and the fourth-moment Poisson tail is exponentially small times a polynomial. Bounded intra-episode motion then gives $\mathbb E\sup_{t\le T}|X_t-X_0|^4=O(T^2)$. The scaled squared positions and ranges are uniformly integrable. In particular ${\rm Var}(X_T)/T\to 2\mathbb E Y_1^2/L^2$, and $N(T)/\sqrt T\Rightarrow(\sqrt2/L)(S_1-I_1)$, with convergence of means.

# 3. Non-Gaussian one-time limit {#non-gaussian-one-time-limit .unnumbered}

Let $E$ be an independent exponential time of mean $1$. By Itô's formula, running extrema moving only where $Y=S$ or $Y=I$, and symmetry of the limiting path, $$(1+\lambda^2/2)\mathbb E e^{i\lambda Y_E}
 =1+2\delta(\mathbb E\cos(\lambda S_E)-1).                     \tag{4}$$ Here the expectation of the time-integrated drift equals the expectation at $E$ by the independent exponential survival law. The martingale has zero expectation since its integrand is bounded and $\mathbb E E=1$. Assume $Y_1\sim N(0,v)$ for $0<\delta<1/2$. Symmetry and scaling force $v>0$, since a degenerate law would make $Y$ identically zero by continuity. Scaling at $E$ gives $\mathbb E e^{i\lambda Y_E}=(1+v\lambda^2/2)^{-1}$, so (4) becomes $$\mathbb E\cos(\lambda S_E)=1-q+\frac{q}{1+v\lambda^2/2},
 \qquad q=\frac{v-1}{2\delta v}.$$ This is the Fourier transform of the finite signed measure $(1-q)\delta_0+q\,{\rm Laplace}(0,\sqrt{v/2})$; the left side is the characteristic function of an independently randomly signed $S_E$. Uniqueness forces its zero-atom mass to be $1-q$. But $S_E>0$ a.s.: scaling makes $\mathbb P(S_t=0)$ constant for $t>0$; the event $\exists t>0:S_t=0$ belongs to the Brownian germ sigma-field by causality. Its probability is $0$ or $1$. In the latter case scaling and reflection would force $S_t=I_t=0$ a.s. for all $t$, contradicting the nontrivial driver. Thus $q=1$ and $v=1/(1-2\delta)$. On the other hand $I_t\le0$ gives $S_t\le(1-\delta)^{-1}\sup_{s\le t}B_s$. At $E$ the Brownian maximum has exponential distribution of rate $\sqrt2$, since its first-hit Laplace transform is $e^{-\sqrt2 x}$. Hence $\mathbb E e^{\lambda Y_E}$ is finite for $0<\lambda<\sqrt2(1-\delta)$. The hypothetical Gaussian scale mixture diverges for $\lambda\ge\sqrt{2/v}=\sqrt{2(1-2\delta)}$, a strictly smaller threshold. This contradiction proves the claim for every $r<1$, not merely a non-Brownian path law.

# 4. Exact diffusion and range {#exact-diffusion-and-range .unnumbered}

The classical doubly perturbed Brownian first-hit transform of Chaumont--Doney [@chaumontdoney2000], reproduced in Chaumont--Doney--Hu [@chaumontdoneyhu2000], Eq. (3.7), p. 231, specializes to $$\mathbb E(e^{-\lambda^2T_b/2}{\bf1}_{T_b<T_{-a}})
 =\frac{\Gamma(2\gamma)}{\Gamma(\gamma)^2}
 \int_0^a\frac{\lambda(\sinh\lambda b)^\gamma(\sinh\lambda u)^{\gamma-1}}
 {(\sinh\lambda(b+u))^{2\gamma}}du$$ for first hits of $Y$, $a,b,\lambda>0$. Let $a\to\infty$ by monotone convergence and $\lambda=\sqrt2$. This yields $\mathbb P(S_E\ge x/\sqrt2)=H_\gamma(x)$ in the hitting kernel. Scaling and layer cake now give $\mathbb E S_1^2=\mathbb E S_E^2=\int_0^\infty xH_\gamma(x)dx$, whereas Itô's formula for $Y_1^2$ yields $\mathbb E Y_1^2=1+\delta\mathbb E(S_1^2+I_1^2)=1+2\delta J_\gamma$. These identities and moment convergence prove the diffusion formula. For numerical quadrature the kernel is bounded by $1$ near zero and decays exponentially at infinity: $t=e^{-2u}$ changes the inner integral to $$H_\gamma(x)=C_\gamma e^{-\gamma x}(1-e^{-2x})^\gamma
 \int_0^1\frac{t^{(\gamma-1)/2}(1-t)^{\gamma-1}}{(1-e^{-2x}t)^{2\gamma}}dt,
 \qquad C_\gamma=\frac{\Gamma(2\gamma)}{\Gamma(\gamma)^2}.$$ For $x\ge1$ the last integral is at most $(1-e^{-2})^{-2\gamma}B((\gamma+1)/2,\gamma)$, giving an explicit tail bound.

To verify the range amplitude put $K_0=\int H_\gamma(x)dx$. Symmetrizing the positive double integral of the hitting kernel gives $$2K_0=C_\gamma\iint_{x,u>0}\frac{(\sinh x\sinh u)^{\gamma-1}(\sinh x+\sinh u)}
 {(\sinh(x+u))^{2\gamma}}du\,dx.$$ Use $z=\sinh((x+u)/2)$, $h=\sinh((x-u)/2)$ with $z>0,\ |h|<z$. The Jacobian is $2/(\sqrt{1+z^2}\sqrt{1+h^2})$; the three hyperbolic factors become $z^2-h^2,\ 2z\sqrt{1+h^2},\ 2z\sqrt{1+z^2}$. Thus $$2K_0=C_\gamma 2^{2-2\gamma}
 \int_0^\infty \frac{z^{1-2\gamma}}{(1+z^2)^{\gamma+1/2}}
 \int_{-z}^z(z^2-h^2)^{\gamma-1}dh\,dz .$$ The inner integral equals $z^{2\gamma-1}B(1/2,\gamma)$, and $\int_0^\infty(1+z^2)^{-\gamma-1/2}dz=B(1/2,\gamma)/2$. Gamma duplication gives $$K_0=\frac{\sqrt\pi}2\frac{\Gamma(\gamma)}{\Gamma(\gamma+1/2)}.$$ Since $\mathbb E S_E=K_0/\sqrt2=(\sqrt\pi/2)\mathbb E S_1$, the limiting range mean from Section 2 and reflection yield the mean-range formula, precisely the predicted source amplitude.

# Scope {#scope .unnumbered}

The outward bias and predicted range formula in [@antalkrapivsky2007], and the classical perturbed Brownian hitting law, are prior ingredients. The new mechanism is exact episode compression and scaling for this lattice process, including its non-Gaussian marginal and coefficient. The result is for fixed $L\ge2,\ S=L,\ r>0$ and the finite source-like initialization, not other spans or dimensions, singular slowdown limits, or biological/empirical applications.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot. The lattice episode, martingale-clock, non-Gaussian and integral arguments were developed and checked algebraically with an AI research agent. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original one-hole model, fresh-episode martingale and clock, the non-Gaussian marginal argument, and the diffusion and range integral calculations.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
