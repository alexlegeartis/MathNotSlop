# Original question

Malrieu (Malrieu 2015) considers unit-speed growth on $[0,\infty)$ and jumps $x\mapsto x/2$ at constant rate $\lambda$. The generator $L$ preserves the polynomials, whose eigenbasis is not orthogonal in $L^2$ of the stationary law. Malrieu asks:

> “is it possible to use the spectral properties of $L$ to get some estimates on the long time behavior of $X$?” *[Malrieu, Open question 1, p. 863](https://www.numdam.org/article/AFST_2015_6_24_4_857_0.pdf#page=8) (Malrieu 2015)*

The question appeared in the December 2014 preprint and in the 2015 journal volume.



**Theorem 1**. *Let the jump factor be $a\in(0,1)$, the jump rate $\lambda>0$, and $\mu$ the invariant law. On the complex space $E=L^p(\mu)$, $1<p<\infty$, put $\beta=\lambda(1-1/p)$ and $d_n=\lambda(1-a^n)$ for $n=0,1,\dots$. For $t>0$, the semigroup $P_t$ and its strong generator $L$ satisfy $$\begin{aligned}
 \sigma(P_t)&=\{z:|z|\le e^{-\beta t}\}
              \cup\{e^{-d_nt}:d_n<\beta\},\tag{1}\\
 \sigma(L)&=\{z:\operatorname{Re}z\le-\beta\}
              \cup\{-d_n:d_n<\beta\}.\tag{2}
\end{aligned}$$ Every listed point outside the disk or half-plane is algebraically simple and has a polynomial eigenfunction. The disk is exactly the non-Fredholm set for $zI-P_t$. In the generator half-plane, $zI-L$ has Fredholm index $+1$ in the interior and is not Fredholm on the boundary. With $\Pi f=\mu(f)\mathbf 1$, $$\lim_{t\to\infty}-\frac1t\log\|P_t-\Pi\|_{p\to p}
       =\min\{\beta,\lambda(1-a)\}.$$ If $a=1/p$, no uniform prefactor is possible at this exact exponent.*



For $a=1/2$ and $p=2$, this means that every exponent below $\lambda/2$ has a uniform prefactor and none exists at $\lambda/2$ itself. This is a stationary $L^p$ operator bound, not an $L^p$ density bound from a deterministic start.

# The invariant weight and the jump part

For a two-sided Poisson process $N$ of rate $\lambda$, the expression $$X_t=\int_{-\infty}^t a^{N(s,t]}\,ds$$ is stationary and follows the prescribed dynamics. The successive backward gaps give $\mu=\mathcal L(\sum_{j\ge0}a^j E_j)$, where the $E_j$ are independent exponential variables of rate $\lambda$. The series is finite by its mean. A common future Poisson process makes the difference of any two starts equal to their initial difference times $a^{N(0,t]}$; bounded Lipschitz tests give uniqueness of the invariant law. Writing $Y=\sum_{j\ge1}a^jE_j$, its density is $$\rho(x)=e^{-\lambda x}m(x),\qquad
 m(x)=\lambda\,\mathbb E[e^{\lambda Y}\mathbf 1_{\{Y\le x\}}].$$ The function $m$ increases to the finite positive limit $\lambda\prod_{j\ge1}(1-a^j)^{-1}$, and $m(x)>0$ for $x>0$: the initial summands can be made small with positive probability, and an independent sufficiently remote tail is small with positive probability by its mean. Hence $\rho\le C e^{-\lambda x}$ everywhere and $\rho\ge c_b e^{-\lambda x}$ for $x\ge b>0$.

Jensen’s inequality and stationarity give $\|P_t\|\le1$. On bounded continuous functions there is strong continuity by pointwise convergence and dominated convergence, and hence on all of $E$ by density. The term with no jumps is the semigroup $J_tf(x)=e^{-\lambda t}f(x+t)$. A change of variable and $m(y-t)\le m(y)$ give $\|J_t\|\le e^{-\beta t}$; the same argument gives strong continuity.

Fix $t>0$, and condition on exactly $n\ge1$ jumps. Then $X_t=cx+U$, where $c=a^n$ and $ct\le U\le t$. If the ordered jump times are $s_1,\dots,s_n$, then $$U=t-(1-a)\sum_{j=1}^n a^{n-j}s_j.$$ Their joint conditional density on the simplex is $n!/t^n$. The derivative in the last time is $-(1-a)$. Integrating the first $n-1$ times shows that $U$ has a density $k$ bounded by $n/[t(1-a)]$. On unweighted $L^p(dx)$ the conditional operator, conjugated by multiplication by $\rho^{1/p}$, has kernel $$K(x,y)=\rho(x)^{1/p}k(y-cx)\rho(y)^{-1/p}.$$ Its support has $cx+ct\le y\le cx+t$, so the density comparison gives $\lvert K(x,y)\rvert\le C e^{-\lambda(1-c)x/p}$. On $x>R$ take the $L^{p'}$-norm on the $y$-interval of length at most $t$, and then the $L^p$-norm on $x>R$; the result tends to zero. Here $p'=p/(p-1)$. On $x\le R$ the kernel is bounded on a bounded rectangle, and finite rectangle kernels approximate it in $L^p_x(L^{p'}_y)$, for instance by refining bounded grid conditional expectations and using dominated convergence. This gives operator-norm approximation by finite-rank operators.

For $B_M=\{N(0,t]>M\}$ of probability $b_M$, Hölder’s inequality gives $$|\mathbb E_x[\mathbf1_{B_M}f(X_t)]|^p
 \le b_M^{p-1}\mathbb E_x[\mathbf1_{B_M}|f(X_t)|^p].$$ After integration against $\mu$, the tail operator has norm at most $b_M^{1-1/p}\to0$. Therefore $P_t-J_t$ is compact.

# Polynomial modes and the semigroup spectrum

The representation of $X_t$ preserves each space of polynomials of degree at most $n$. On that finite-dimensional space the generator is $q'+\lambda(q(a\,\cdot)-q)$, by separating zero, one and several jumps as $t\downarrow0$. This limit holds in $E$ since it holds on the polynomial coefficients. Its distinct diagonal entries are $-d_n$. There are therefore monic eigenpolynomials $Q_n$ of each degree, with $LQ_n=-d_nQ_n$, $P_t Q_n=e^{-d_nt}Q_n$, and $Q_0=1$. Their linear span is dense: if $g\in L^{p'}(\mu)$ annihilates all polynomials, then $\int e^{zx}g(x)\mu(dx)$ is analytic for $\operatorname{Re}z<\lambda/p$ by Hölder’s inequality and the exponential tail. Its derivatives at zero vanish; uniqueness of the Fourier transform of the finite measure $g\mu$ gives $g=0$.

The operator $zI-J_t$ is invertible for $|z|>e^{-\beta t}$. For $|z|<e^{-\beta t}$ it has an infinite-dimensional kernel: choose any seed $h$ supported in a fixed compact subinterval of $(0,t)$, and let $f(v+kt)=(ze^{\lambda t})^k h(v)$ for $0<v<t,\ k\ge0$, with the zeroth power equal to one. The exponential density bound shows $f\in E$; the geometric ratio governing its $p$th power norm is $(|z|e^{\beta t})^p<1$. Direct substitution gives $J_tf=zf$, including at zero. Openness of the Fredholm set extends non-Fredholmness to the circle. Compactness of $P_t-J_t$ transfers this classification to $zI-P_t$, with index zero outside the disk. If it is not invertible there, its proper closed range has a nonzero annihilating functional. Unless $z=e^{-d_nt}$ for some $n$, that functional annihilates every $Q_n$, which is impossible. The other points are eigenvalues. By testing on all $Q_j$, their Riesz projections have range exactly $\mathbb C Q_n$. This proves (1), including simplicity.

# The generator spectrum and the rate

The generator of $J_t$ is $A=f'-\lambda f$. Its domain consists of the locally absolutely continuous functions on $(0,\infty)$ with $f,f'\in E$, without a boundary condition at zero. In one direction use $J_t f-f=\int_0^tJ_s(f'-\lambda f)\,ds$; conversely a difference quotient converging in $E$ gives the distributional derivative on compact subintervals, where the density is equivalent to Lebesgue measure.

For real $s>0$, the resolvents satisfy $$(sI-L)^{-1}-(sI-A)^{-1}
   =\int_0^\infty e^{-st}(P_t-J_t)\,dt .$$ This is a norm integral of compact operators. Indeed, finite-rank conditional expectations $D_j$ on refining finite partitions converge strongly to the identity both in $E$ and in its dual. For each compact $K$, $D_jKD_j\to K$ in norm, by uniform convergence on the compact images of the unit balls under $K$ and $K^*$. Thus $t\mapsto P_t-J_t$ is the pointwise norm limit of the norm-continuous maps $t\mapsto D_j(P_t-J_t)D_j$; the integrand is norm measurable and integrably bounded. The resolvent difference is compact.

For $\operatorname{Re}z>-\beta$, the growth bound of $J_t$ gives a resolvent for $A$. For $\operatorname{Re}z<-\beta$, set $c=z+\lambda$. A bounded right inverse for $zI-A$ is $$f(x)=-\int_1^x e^{c(x-y)}h(y)\,dy .$$ For $x\ge1$, conjugating by $\rho^{1/p}$ bounds the kernel by $C e^{-(\lambda/p-\operatorname{Re}c)(x-y)}$ on $1\le y\le x$, so Young’s inequality applies. For $0<x\le y\le1$ the conjugated kernel is bounded, since $\rho(x)/\rho(y)\le e^\lambda$. We have $f'=cf-h$, hence $f\in D(A)$; the kernel of $zI-A$ is spanned by $e^{cx}\in E$. The index is consequently $+1$. At $\operatorname{Re}z=-\beta$ this exponential is not in $E$, so the kernel is zero. But for nonzero $\chi\in C_c^\infty(1,2)$, $$\|e^{cx}\chi(x/R)\|_p\asymp R^{1/p},\qquad
 \|(zI-A)(e^{cx}\chi(x/R))\|_p=O(R^{1/p-1}).$$ Thus the range is not closed.

For $T=L,A$, the bounded operator $I+(z-s)(sI-T)^{-1}$ is $(zI-T)(sI-T)^{-1}$, with the same invertibility and index as $zI-T$ on its graph-norm domain. The two bounded operators differ by a compact operator. Hence $zI-L$ has the claimed Fredholm classification. Its index $+1$ in the open left half-plane implies a nontrivial kernel there. Outside the half-plane, the same annihilator and projection arguments using the $Q_n$ yield (2). This proves the generator formula without assuming spectral mapping.

The projection at $1$ is $\Pi$, by testing on all $Q_n$ and using stationarity. On $\ker\mu$, (1) gives spectral radius $\exp[-t\min\{\beta,\lambda(1-a)\}]$. Gelfand’s formula applied at integer times gives the claimed log rate on this subspace. At arbitrary times use the contraction for the fractional part to bound the norm from above, and the spectral radius at time $t$ to bound it below. Removing the constant part changes the norm by at most the factor $\|I-\Pi\|\le2$. This proves the rate.

# Failure of a prefactor at the critical exponent

Suppose $a=1/p$ and $U_t=e^{\beta t}P_t|_{\ker\mu}$ is uniformly bounded. It fixes $Q_1=x-\int x\,d\mu$. Choose a continuous functional $g$ on $\ker\mu$ with $g(Q_1)=1$ and take a weak-\* cluster point of the bounded averages $T^{-1}\int_0^T g\circ U_t\,dt$ as $T\to\infty$, interpreted pointwise on the space. The shift of an averaging interval by any fixed $u\ge0$ changes the average by $O(u/T)$ in norm. The limit is consequently invariant under every $U_u$ and still equals $1$ on $Q_1$. Extend it by zero on constants to $\ell\in E^*$. Then $\ell(Lf)=-\beta\ell(f)$ on $D(L)$ and $\ell(x)=1$.

For $0\le u<\lambda/p$, the function $F_u(x)=e^{ux}$ belongs to $D(L)$ with $LF_u=uF_u+\lambda(F_{au}-F_u)$. To see this directly, condition on the number of jumps up to $t$: the no-jump derivative and the one-jump limit give the displayed formula, and the term with at least two jumps is $O(t^2)e^{u(x+t)}$. The envelope $e^{ux}$ is in $E$. Thus with $\phi(u)=\ell(F_u)$, $$(\lambda a-u)\phi(u)=\lambda\phi(au),\qquad
 \phi(0)=0,\qquad \phi'(0)=1 .$$ The derivative follows by dominated convergence in $E$ near zero. Iterating the identity and letting the number of steps go to infinity gives $$\phi(u)=u\prod_{j\ge0}(1-u a^j/(\lambda a))^{-1}.$$ As $u\uparrow\lambda a=\lambda/p$ the $j=0$ term gives a simple pole, whereas Hölder’s inequality and the exponential density bound give $|\phi(u)|\le \|\ell\|\|F_u\|_p
=O((\lambda/p-u)^{-1/p})$. Since $p>1$, this is a contradiction.

# Related Work

Guillemin, Robert and Zwart (Guillemin, Robert, and Zwart 2004) developed the stationary exponential-functional description for additive-increase, multiplicative-decrease models. Malrieu (Malrieu 2015, sec. 3.1) already gives the polynomial modes, and his Section 3.2 and Theorem 3.4 give Wasserstein and total-variation convergence. The latter already attains exponent $\lambda/2$ in total variation for the stated starting laws. These are different from an operator bound on arbitrary $L^2(\mu)$ functions.

Monmarché (Monmarché 2015, sec. 4.1) gives a valid derivative-controlled $L^2$ estimate in Proposition 4.4 (Proposition 18 in arXiv v5). The paragraph thereafter states that the polynomial modes are the only $L^2$ eigenfunctions. Density of the polynomial eigenvectors does not imply that assertion for this nonnormal operator. In fact at $p=2$ every point with real part strictly below $-\lambda/2$ is an eigenvalue, by the index calculation above. The polynomial modes are correct; the asserted exhaustiveness is not. Targeted searches of the recent literature, including 2025 and 2026, did not locate the same full spectra. Results for TCP with a state-dependent rate do not give the present computation.

# AI Usage

OpenAI Dot developed the no-jump compact-perturbation argument, the Fredholm calculation for the translation generator, and the sharp operator-norm exponent using the dense polynomial modes.

# AI Reviewers

A separate OpenAI research agent checked the stationary weight, the compactness of the positive-jump part, the resolvent and Fredholm arguments, the spectral formulas, and the passage to the all-time operator-norm rate. The same reviewer independently reconstructed and checked the critical-exponent obstruction. No Lean formalization is claimed.





Guillemin, Fabrice, Philippe Robert, and Bert Zwart. 2004. “AIMD Algorithms and Exponential Functionals.” *Annals of Applied Probability* 14 (1): 90–117. <https://doi.org/10.1214/aoap/1075828048>.





Malrieu, Florent. 2015. “Some Simple but Challenging Markov Processes.” *Annales de La Faculté Des Sciences de Toulouse. Mathématiques* 24 (4): 857–83. <https://doi.org/10.5802/afst.1468>.





Monmarché, Pierre. 2015. “On $\mathcal H^1$ and Entropic Convergence for Contractive PDMP.” *Electronic Journal of Probability* 20 (128): 1–30. <https://doi.org/10.1214/EJP.v20-3581>.




