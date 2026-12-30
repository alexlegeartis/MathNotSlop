# Positive Liouville property for Gaussian Ornstein–Uhlenbeck semigroups (2004)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

We prove that every nonnegative harmonic function of a centered Gaussian Ornstein–Uhlenbeck semigroup is constant when the semigroup is strong Feller and the spectral bound of its drift generator is nonpositive. This holds on a separable Hilbert space, under the usual trace-class stochastic convolution and null-control assumptions. Positivity bounds the Gaussian variance of every supporting functional of the harmonic function, eliminating the finite-dimensional center spectral subspace; the remaining exponentially stable projection has an invariant Gaussian measure. In finite dimension, a separate argument proves semigroup invariance of every nonnegative distributional solution of the stationary Ornstein–Uhlenbeck equation, without assuming any growth at infinity. This also resolves the positive Liouville conjecture for all hypoelliptic Ornstein–Uhlenbeck operators with nonpositive real parts of drift eigenvalues.

## Original question

Priola and Zabczyk, *Harmonic functions for generalized Mehler semigroups*, Quaderno n. 35/2004, [Section 6, Problem 1, p. 13](https://iris.unito.it/retrieve/handle/2318/62663/755313/PriolaZabczyk_Mehlerquad.pdf#page=17), ask whether spectral bound at most zero forces all positive harmonic functions to be constant. They emphasize that this was unknown

> even in finite dimension and for strong Feller Gaussian Ornstein-Uhlenbeck semigroups.

The book chapter appeared in 2005–2006 ([DOI](https://doi.org/10.1201/9781420028720.ch20)). Their harmonic functions are nonnegative finite-valued Borel functions invariant under the transition semigroup, not merely solutions of a differential equation.

The finite-dimensional differential equation question was explicitly posed again by Kogoj, Lanconelli and Tralli in [Conjecture (C), p. 139](https://mathematicalanalysis.unibo.it/article/download/23493/20363#page=4), *On a long standing conjecture: positive Liouville theorem for hypoelliptic Ornstein–Uhlenbeck operators*. It asks whether hypoellipticity together with nonpositive real parts of all drift eigenvalues implies the positive Liouville property. Their Theorem 2.1 gives the strictly stable case, and Theorem 1.2 records their result for purely imaginary drift spectrum. We prove the full centered Gaussian semigroup case and the unrestricted finite-dimensional PDE case, including mixed stable and imaginary spectra. We do not make a claim about arbitrary non-Gaussian Mehler noise.

## Theorem

Let $H$ be a separable real Hilbert space, let $A$ generate a $C_0$-semigroup $S(t)$ of bounded linear operators on $H$, and let $B:U\to H$ be a bounded operator from a real Hilbert space. Assume
$$
 Q_t=\int_0^t S(r)BB^*S(r)^*\,dr
$$
is trace class for every $t>0$. The centered Gaussian Ornstein–Uhlenbeck semigroup is
$$
 P_tf(x)=\int_H f(S(t)x+y)\,N(0,Q_t)(dy).
$$
Suppose that, for some $T>0$,
$$
 S(T)H\subset\operatorname{ran}Q_T^{1/2},\tag{NC}
$$
and that $s(A):=\sup_{\lambda\in\sigma(A)}\operatorname{Re}\lambda\le0$. The inclusion (NC) follows from the strong Feller assumption in this Gaussian setting. Then every finite-valued nonnegative Borel function $u$ on $H$ invariant under all $P_t$ is constant.

In finite dimension, let $A,Q$ be real $n\times n$ matrices, with $Q$ symmetric nonnegative and $(A,Q^{1/2})$ satisfying the Kalman rank condition. If $s(A)\le0$, then
$$
 Lf(x)=\tfrac12\operatorname{tr}(Q D^2f(x))+\langle Ax,Df(x)\rangle
$$
has the positive Liouville property: every nonnegative distributional solution of $Lu=0$ on $\mathbb R^n$ represented by a locally integrable function is constant in its smooth hypoelliptic representative. No growth restriction is imposed. The diffusion matrix in Kogoj–Lanconelli–Tralli's convention is $Q/2$ and their drift is $A$.

## Compact linear dynamics

We first show that (NC) implies a decomposition into an exponentially stable part and a finite-dimensional center, with no restriction on the Jordan blocks. By (NC), the operator $Q_T^{-1/2}S(T):H\to(\ker Q_T)^\perp$ is defined on all $H$; here $Q_T^{-1/2}$ denotes the inverse of $Q_T^{1/2}$ on its range with values in $(\ker Q_T)^\perp$. If $x_j\to x$ and $Q_T^{-1/2}S(T)x_j\to v$, continuity of $Q_T^{1/2}$ gives $Q_T^{1/2}v=S(T)x$, and uniqueness gives the graph closed. Hence $Q_T^{-1/2}S(T)$ is bounded by the closed graph theorem and
$$
 K:=S(T)=Q_T^{1/2}(Q_T^{-1/2}S(T))
$$
is compact because $Q_T^{1/2}$ is Hilbert–Schmidt. This is the compactness observation of Priola and Zabczyk, p. 9.

Use the complexification and the compact operator spectral theorem. For any nonzero eigenvalue $\lambda$ of $K$, the associated finite-dimensional Riesz subspace $F_\lambda$ is invariant under every $S(t)$, since $S(t)$ commutes with $K$ and its resolvent. On $F_\lambda$ the restricted semigroup has matrix generator $A_\lambda$, which coincides with the restriction of $A$ there. Thus $K|_{F_\lambda}=\exp(TA_\lambda)$, so $|\lambda|>1$ is impossible: an eigenvalue $\zeta$ of $A_\lambda$ would satisfy $\exp(T\operatorname{Re}\zeta)=|\lambda|>1$, giving an eigenvalue of $A$ with positive real part.

The nonzero spectrum of a compact operator can only accumulate at zero. Consequently the collection of $K$-eigenvalues on the unit circle is finite, and the sum of their Riesz subspaces $H_c$ is finite-dimensional (possibly zero). Put $H_s$ equal to the complementary Riesz subspace and let $P_c,P_s$ be the bounded projections. All are invariant for $S(t)$. The decomposition can be taken over the reals because the selected spectrum is invariant under conjugation. On $H_s$, the restriction $K_s$ has spectral radius strictly less than one. Gelfand's formula supplies constants $C>0$ and $0<r<1$ with $\|K_s^k\|\le Cr^k$ for every $k\ge0$. Since the semigroup is uniformly bounded on $[0,T]$, writing $t=kT+\tau$ yields
$$
 \|S_s(t)\|\le C_1e^{-\gamma t},\qquad \gamma>0.\tag{1}
$$
Here $S_s(t)$ denotes the restriction to $H_s$.

The dual decomposition $H=\operatorname{ran}P_c^*\dotplus\operatorname{ran}P_s^*$ is invariant under $S(t)^*$. The adjoint action on $\operatorname{ran}P_c^*$ is conjugate to the finite-dimensional adjoint of the action on $H_c$, so $K^*$ there has all eigenvalues of modulus one. In particular no nonzero vector in that subspace has powers tending to zero: in a complex Jordan form, the last nonzero coordinate in any upper-triangular Jordan block is multiplied by $\lambda^k$, of constant modulus. The action on $\operatorname{ran}P_s^*$ decays exponentially by (1) and boundedness of $P_s$.

## Convexity and supporting functionals

Priola–Zabczyk's Theorem 5.1 applies to the present Gaussian setting (take $\nu_t=\delta_0$ in their Hypothesis 4.1) and gives convexity of $u$. Its ingredients are the Cameron–Martin formula and the null-control-with-vanishing-energy theorem of Priola–Zabczyk (2003), used as their Eq. (4.14):
$$
 \|Q_t^{-1/2}S(t)h\|\longrightarrow0\quad(t\to\infty)
 \quad\text{for every }h\in H.
$$
Here (NC) holds for all $t\ge T$ because $S(t)=S(T)S(t-T)$ and $\operatorname{ran}Q_T^{1/2}\subset\operatorname{ran}Q_t^{1/2}$, the latter by $Q_t\ge Q_T$ and the operator range inclusion lemma. The cited vanishing-energy theorem applies since the semigroup is eventually compact, as shown above, with $s(A)\le0$ and (NC).

Their Lemma 5.2 is valid for nonnegative functions, not just bounded ones. Applying the Cameron–Martin formula in opposite directions and using $\cosh v\ge1$ gives, by $P_tu=u$,
$$
 \frac{u(x+h)+u(x-h)}2
 \ge \exp[-\tfrac12\|Q_t^{-1/2}S(t)h\|^2]u(x).
$$
The limit gives midpoint convexity. A finite Borel midpoint-convex function on $H$ is continuous and convex. Indeed, the symmetric midpoint-convex Borel sets $E_n=\{x:u(x)\le n,\ u(-x)\le n\}$ cover $H$; one is nonmeagre by the Baire category theorem. Its Baire property implies $E_n-E_n$ contains a neighborhood of zero: two translates are comeagre in overlapping open neighborhoods. Symmetry and midpoint convexity imply $E_n-E_n\subset2E_n$, so $u$ is bounded above near zero.

Midpoint convexity gives boundedness above near every $x$ by expressing $x+h/2=(2x+h)/2$ for $h$ near zero. If $u(x+y)\le M$ for small $y$, then the dyadic midpoint inequality gives $u(x+y)-u(x)\le 2^{-k}(M-u(x))$ whenever $2^ky$ is in that neighborhood; the lower bound follows by reflection. Thus $u$ is continuous and convex.

For each $x\in H$, Hahn–Banach applied to the continuous sublinear directional derivative at $x$ gives a supporting vector $a\in H$:
$$
 u(y)\ge u(x)+\langle a,y-x\rangle\qquad(y\in H).\tag{2}
$$
The use of an affine supporting functional for OU semigroups is also present in Priola (2024); we use the additional positivity of the function.

Fix such a supporting vector $a$ and write $b=u(x)-\langle a,x\rangle$. Since $u\ge0$, we have $u(y)\ge(\langle a,y\rangle+b)_+$. Let $Y_t\sim N(0,Q_t)$. By harmonicity,
$$
 u(0)=\mathbb E u(Y_t)\ge\mathbb E(\sigma_t Z+b)_+,
 \quad \sigma_t^2=\langle Q_ta,a\rangle,\quad Z\sim N(0,1).
$$
The positive part is one-Lipschitz, so the right-hand side is at least $\sigma_t/\sqrt{2\pi}-|b|$. Hence $\sigma_t$ is bounded in $t$. By monotone convergence,
$$
 \int_0^\infty\|B^*S(r)^*a\|^2\,dr<\infty.\tag{3}
$$

Write $a=a_c+a_s$ using the adjoint Riesz projections. Since $S(r)^*a_s$ decays exponentially and $B$ is bounded, $B^*S(r)^*a_s$ belongs to $L^2(0,\infty;U)$. Thus (3) also holds for $a_c$ by the triangle inequality in $L^2$.

On the finite-dimensional center adjoint space $Q_T$ is a positive definite quadratic form. If $\langle Q_Tw,w\rangle=0$, then $Q_T^{1/2}w=0$, so $w$ is perpendicular to $\operatorname{ran}Q_T^{1/2}$ and hence to $S(T)H$ by (NC). Thus $S(T)^*w=0$, forcing $w=0$ on the center adjoint space, where $S(T)^*$ is invertible. Compactness of its unit sphere gives
$$
 \langle Q_Tw,w\rangle\ge c\|w\|^2
 \quad (w\in\operatorname{ran}P_c^*).
$$
For every $k\ge0$,
$$
 \begin{aligned}
 \int_{kT}^{(k+1)T}\|B^*S(r)^*a_c\|^2\,dr
 &=\langle Q_T(S(T)^*)^ka_c,(S(T)^*)^ka_c\rangle\\
 &\ge c\|(S(T)^*)^ka_c\|^2.
 \end{aligned}
$$
If $a_c\ne0$, these norms do not tend to zero, so their square sum diverges, contradicting (3). Hence every supporting vector $a$ lies in $\operatorname{ran}P_s^*$ and annihilates $H_c$.

For $x\in H$ and $h\in H_c$, (2) at $x$ gives $u(x+h)\ge u(x)$, and (2) at $x+h$ gives the reverse. Thus $u(x)=v(P_sx)$ for a continuous nonnegative convex function $v:H_s\to[0,\infty)$. We have used adjoint Riesz projections rather than orthogonal projections, allowing nonnormal drift and arbitrary cross covariance.

## Stable projection and constancy

View $P_s$ as a bounded map from $H$ to the Hilbert subspace $H_s$. With $S_s(t)=S(t)|_{H_s}$, the projected covariance is
$$
 R_t=P_sQ_tP_s^*,
$$
where the adjoint of this map acts from $H_s$ to $H$. The projected OU semigroup is
$$
 \widetilde P_tv(z)=\int_{H_s}v(S_s(t)z+y)\,N(0,R_t)(dy).
$$
The function $v$ is harmonic for this semigroup because $P_sS(t)=S_s(t)P_s$ and $u=v\circ P_s$. No independence between the discarded and retained components is necessary.

The increasing family $R_t$ has a trace-class limit $R_\infty$ in trace norm. Indeed,
$$
 R_{(k+1)T}-R_{kT}=S_s(kT)R_T S_s(kT)^*,
$$
whose trace is bounded by $\|S_s(kT)\|^2\operatorname{Tr}R_T$, summable over $k$ by (1). Between these integer multiples the tail is positive and bounded in trace by the next complete block. The identity
$$
 R_\infty=R_t+S_s(t)R_\infty S_s(t)^*
$$
shows that $\pi=N(0,R_\infty)$ is invariant for the stable projected semigroup.

For every $z\in H_s$, the laws $N(S_s(t)z,R_t)$ converge weakly to $\pi$. For example, take independent centered Gaussians $Y_t$ and $Z_t$ of covariances $R_t$ and $R_\infty-R_t$. The law of $Y_t+Z_t$ is $\pi$ and $\mathbb E\|Z_t\|^2=\operatorname{Tr}(R_\infty-R_t)\to0$. Together with $\|S_s(t)z\|\to0$, this coupling proves weak convergence. The Portmanteau inequality for nonnegative continuous $v$ and its harmonicity yield
$$
 m:=\int v\,d\pi\le\liminf_{t\to\infty}\widetilde P_tv(z)=v(z)
 \qquad(z\in H_s).
$$
In particular $m$ is finite, even if $v$ was not assumed integrable. Since $v\ge m$ and $\int v\,d\pi=m$, continuity implies $v=m$ on the support of $\pi$.

For completeness, this support need not have been assumed to be the entire projected space. Let $K_\infty=\overline{\operatorname{ran}R_\infty^{1/2}}$ denote the support. The Gaussian $N(0,R_t)$ is supported on $K_\infty$ for every $t$, since $R_t\le R_\infty$. Also $R_T=(P_sQ_T^{1/2})(P_sQ_T^{1/2})^*$, so
$$
 \overline{\operatorname{ran}(P_sQ_T^{1/2})}
 =\overline{\operatorname{ran}R_T^{1/2}}\subset K_\infty,
$$
by equality of orthogonal complements of these ranges. By (NC), for $z\in H_s$,
$$
 S_s(T)z=P_sS(T)z\in\operatorname{ran}(P_sQ_T^{1/2})\subset K_\infty.
$$
Thus the projected OU transition law at $T$ is supported on $K_\infty$, and $v(z)=\widetilde P_Tv(z)=m$. This includes the case $H_s=\{0\}$ and does not rely on an invariant measure for the original process. The Hilbert Gaussian assertion is proved.

## From the finite-dimensional PDE to semigroup invariance

Let $Q$ be nonnegative and suppose the Kalman condition holds. Then $Q_t=\int_0^t e^{rA}Qe^{rA^*}\,dr$ is strictly positive definite for $t>0$: the condition $a^TQ_ta=0$ implies $Q^{1/2}e^{rA^*}a=0$ on $[0,t]$, and differentiation at zero implies orthogonality to every Kalman column. Thus (NC) holds, and all finite-dimensional Gaussian transition densities are smooth and strictly positive.

Let $u\ge0$ be a distributional solution of $Lu=0$. Hypoellipticity gives a smooth representative, nonnegative everywhere by continuity. The linear SDE $dX_t=AX_t\,dt+Q^{1/2}dW_t$ has an explicit nonexplosive strong solution. Itô's formula, stopped on bounded exit domains, shows that $u(X_t)$ is a nonnegative local martingale. Fatou on these stopping times yields
$$
 P_tu(x)\le u(x)\qquad(t\ge0).\tag{4}
$$
No uniform integrability of the stopped martingales is assumed. We prove equality by using narrower Gaussian densities and the stationary PDE.

Write $p_t(x,y)$ for the Gaussian with mean $e^{tA}x$ and covariance $Q_t$. Given $0<\varepsilon<T_1$, choose $S_1>T_1$. By (4) at zero,
$$
 \int_{\mathbb R^n}u(y)p_{S_1}(0,y)\,dy\le u(0)<\infty.\tag{5}
$$
For $t\in[\varepsilon,T_1]$, all covariance matrices are bounded and bounded below; furthermore
$$
 Q_{S_1}-Q_{T_1}=e^{T_1A}Q_{S_1-T_1}e^{T_1A^*}>0.
$$
Hence $Q_t^{-1}-Q_{S_1}^{-1}\ge Q_{T_1}^{-1}-Q_{S_1}^{-1}\ge cI>0$. For fixed $x$, the ratio $p_t(x,y)/p_{S_1}(0,y)$ is bounded by $C\exp(-c'|y|^2)$ after completing the square, since the mean $e^{tA}x$ is bounded. First and second $y$-derivatives of $p_t$ and its $t$-derivative are polynomials of degree at most two in $y$, with uniformly bounded coefficients, times $p_t$. The formal adjoint
$$
 L_y^*w=\tfrac12\operatorname{tr}(QD_y^2w)-\operatorname{div}_y(Ay\,w)
$$
has similar polynomial factors when applied to $p_t$. Thus $p_t$ and all these expressions, even multiplied by any fixed polynomial in $|y|$, are dominated uniformly by $C p_{S_1}(0,y)$. This supplies integrable domination against $u$ by (5).

Take a smooth compactly supported cutoff $\chi_R(y)=\chi(y/R)$, equal to one for $|y|\le R$ and zero for $|y|\ge2R$, with $0\le\chi\le1$. The distributional equality $Lu=0$ gives
$$
 \begin{aligned}
 0&=\int u(y)L_y^*(\chi_R(y)p_t(x,y))\,dy\\
 &=\int u(y)\chi_R(y)L_y^*p_t(x,y)\,dy+\int u(y)E_R(t,x,y)\,dy,
 \end{aligned}
$$
where the error $E_R$ is a sum of the terms
$$
 \tfrac12p_t\operatorname{tr}(QD^2\chi_R)
 +\langle QD_y p_t,D\chi_R\rangle
 -p_t\langle Ay,D\chi_R\rangle.
$$
These are supported on $R\le|y|\le2R$. The Gaussian estimates and bounded cutoff derivatives for $R\ge1$ dominate the error by $Cp_{S_1}(0,y)$, with pointwise limit zero. Letting $R\to\infty$ by dominated convergence gives $\int u L_y^*p_t=0$. The explicit Gaussian density satisfies the forward Kolmogorov equation $\partial_t p_t=L_y^*p_t$, so differentiating the integral using the same uniform domination yields
$$
 \frac{d}{dt}P_tu(x)=0\qquad(t>0).
$$
Thus $P_tu(x)$ is constant in $t>0$, since $\varepsilon,T_1$ were arbitrary. As $t\downarrow0$, $X_t^x\to x$ almost surely, and Fatou and continuity give $u(x)\le\liminf P_tu(x)$. Together with (4), this proves $P_tu(x)=u(x)$ for every $t\ge0$.

Apply the Hilbert-space result in finite dimension with $B=Q^{1/2}$. All its hypotheses hold, so $u$ is constant. This proves the full finite-dimensional Conjecture (C) without a growth restriction. No stronger statement for nonnegative superharmonic functions is asserted.

## Related work

Priola and Zabczyk (2003), [*Null controllability with vanishing energy*](https://doi.org/10.1137/S0363012902409970), give the Gaussian energy estimate used by their 2004 preprint. Their [2004 JFA paper](https://doi.org/10.1016/j.jfa.2004.04.001) proves a bounded Liouville theorem, and their generalized Mehler chapter gives convexity of positive semigroup harmonics (Theorem 5.1). [Kogoj–Lanconelli–Priola (2020)](https://doi.org/10.3934/mine.2020031) establish earlier restricted cases by recurrence. [Priola (2024)](https://doi.org/10.1515/agms-2024-0013) uses convex supporting affine functions, in particular Lemma 4.2 and Eqs. (4.2)–(4.3), to eliminate certain polynomially growing Jordan directions. His Theorem 3.1 gives convexity for positive semigroup-harmonic functions; Proposition 3.2 and Corollary 3.3 deal with PDE-to-semigroup invariance under an exponential growth restriction, Theorem 3.4 treats sublinear growth, and Theorem 4.1 assumes positive definite diffusion and exponential growth. The new argument uses the positive part of each supporting affine function to bound its Gaussian variance and eliminate all center directions. The unrestricted PDE invariance argument is separate.

[Kogoj–Lanconelli–Tralli's survey](https://doi.org/10.60923/issn.2240-2829/23493) poses Conjecture (C) explicitly on p. 139 and credits the purely imaginary spectrum and strictly stable cases in Theorems 1.2 and 2.1. Their [later JFA article](https://doi.org/10.1016/j.jfa.2026.111707), online in 2026 (2027 issue), proves the purely imaginary spectrum case in Theorem 1.1 and states the full mixed-spectrum question in Section 1. Their survey describes previous mixed cases with small neutral dimension and references a preprint on supersolutions. That preprint was not independently retrieved; we do not claim to have checked its full text. The present theorem covers the remaining general mixed spectra and the centered Gaussian Hilbert-space question. It does not assert a positive Liouville theorem for arbitrary non-Gaussian generalized Mehler semigroups.

## AI Usage

OpenAI Dot developed the argument, searched the related literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher checked the original question, the complete proof, the relevant prior work and the exact scope.
