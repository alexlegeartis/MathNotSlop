# Original question and related work

Writing $C_\Omega$ for the least constant in $$\int_\Omega |u|\,|\nabla u|\le C_\Omega\int_\Omega|\nabla u|^2 ,$$ Denzler (Denzler 2004, 338) asks:

> *does there exist a function that saturates the inequality*

He poses this on bounded domains with zero mean or Dirichlet data, and asks separately for sharp constants on model domains. Denzler proves the one-dimensional zero-mean result and suggests relaxation; the zero-boundary interval case goes back to Opial. Multidimensional box estimates, including ones with conditions on selected faces, are discussed by Yin (Yin 2021). They do not give the present general attainment or ball constant.



**Theorem 1**. *The sharp constant is attained by a nonzero function in $V=H^1_0(\Omega)$ for every nonempty bounded open $\Omega\subset\mathbb R^d$. It is also attained in $V=\{v\in H^1(\Omega):\int_\Omega v=0\}$ if $H^1(\Omega)\hookrightarrow L^2(\Omega)$ is compact and the mean-zero Poincaré inequality holds, in particular on bounded connected Lipschitz domains.*



# A relaxation with a distinguished parameter

For $\lambda\ge0$ put $$h(\lambda)=\inf_{v\in V,\ \|v\|_2=1}\big\|(|\nabla v|-\lambda |v|)_+\big\|_2 .$$ This is decreasing in the weak sense and is $1$-Lipschitz. Poincaré gives $h(0)>0$, so $h(\lambda)=\lambda$ has a unique positive root. The infimum is attained: bounded cost bounds $\|\nabla v\|_2$ by the cost plus $\lambda$. Extract weak $H^1$ and strong $L^2$ convergence. The latter lets us substitute the limiting $|v|$ in the threshold at an $o(1)$ error in the norm; the resulting convex functional of the gradient is weakly lower semicontinuous. For $H_0^1$ the compact embedding on bounded opens follows by zero extension to a fixed ball. At the root, homogeneity gives $$F(v):=\int_\Omega\left[(|\nabla v|-\lambda|v|)_+^2-\lambda^2v^2\right]\ge0$$ for every $v\in V$, with equality at a nonzero $u$. The unrelaxed functional $\int_\Omega[|\nabla v|^2-2\lambda |v||\nabla v|]$ majorizes $F(v)$. We show equality at $u$; this gives $C_\Omega=1/(2\lambda)$.

# Where the relaxation could be strict

Let $A=(|\nabla u|-\lambda|u|)_+\nabla u/|\nabla u|$ with zero value at zero gradient. The first variation gives in distributions $$\label{EL}
 -\operatorname{div}A=g:=\lambda\operatorname{sgn}(u)|A|+\lambda^2u+b .$$ Indeed the integrand is differentiable at nonzero $u$ and at $(u,\nabla u)=(0,0)$ by quadratic growth; on $\{u=0\}$ the gradient vanishes almost everywhere. Difference quotients along a variation $v$ are dominated by a constant times $(|u|+|\nabla u|+|v|+|\nabla v|)(|v|+|\nabla v|)$. Here $b=0$ in the Dirichlet case, whereas the first variation in mean-zero directions leaves a constant multiplier $b$.

Set $B=\nabla u-A$. Then $|B|\le\lambda|u|$, $-\Delta u=-\operatorname{div}B+g$, and $|g|\le C(1+|u|+|\nabla u|)$. Consequently $u\in W_{\mathrm{loc}}^{1,s}$ for every finite $s$, in particular $u$ is continuous. Here are the details of this bootstrap. Starting with $u\in W_{\mathrm{loc}}^{1,p}$, $p\ge2$, Sobolev embedding puts $u,B\in L_{\mathrm{loc}}^s$ whenever $s\ge p$ is finite and $1/s>1/p-1/d$, whereas $g\in L_{\mathrm{loc}}^p$. Cut off $B,g$ on a compactly contained larger ball and solve the Poisson equation by its fundamental solution. The gradient of the divergence potential is bounded in $L^s$ by the order-zero Calderón–Zygmund estimate; the gradient of the scalar potential belongs locally to $L^s$ by Young’s inequality for the order-one kernel. The discrepancy on a smaller ball is harmonic. Iterating finite gains in $1/p$ gives the assertion.

On every relatively compact fixed-sign region $u\ne0$, one has $A\in H_{\mathrm{loc}}^1$. At two translated points write $p_i=\nabla u_i=A_i+t_i z_i$, where $t_i=\lambda|u_i|$ and $z_i\in\partial|A_i|$ (if $A_i=0$ choose $z_i=p_i/t_i$). Monotonicity of the subgradient gives $$\delta p\cdot\delta A\ge|\delta A|^2-|\delta t|\,|\delta A|.$$ For a small translation by $h$, subtract <a href="#EL" data-reference-type="eqref" data-reference="EL">[EL]</a> at the two points and test by $\eta^2\delta u$, with smooth compactly supported cutoff $\eta$. Then $$\int\eta^2\delta A\cdot\delta p
 =\int\eta^2\delta g\,\delta u-2\int\eta\,\delta u\,\nabla\eta\cdot\delta A.$$ Since $|\delta g|\le\lambda|\delta A|+\lambda^2|\delta u|$ on a fixed-sign neighborhood and $|\delta t|\le\lambda|\delta u|$, absorption gives $\int\eta^2|\delta A|^2\le C\int_{\mathrm{supp}(\eta)}|\delta u|^2=O(|h|^2)$. This proves the claimed difference-quotient bound. Each component of $A$ has zero derivative almost everywhere where it vanishes. Thus <a href="#EL" data-reference-type="eqref" data-reference="EL">[EL]</a> forces $u=c:=-b/\lambda^2$ almost everywhere on $\{u\ne0,A=0\}$. In the Dirichlet case $c=0$ and this set is null; hence replacing the positive-part square by the ordinary square costs nothing.

# Eliminating a nonzero plateau under the mean constraint

Suppose $E=\{u=c\}$ has positive measure and $c\ne0$. Fix $s>d$ and choose distinct $x_1,x_2\in E$ which are Lebesgue points of $|\nabla u|^s$ with value zero; almost all points of $E$ qualify by Sobolev locality. Scaled Morrey on $B_{2r}(x_i)$ gives $$\sup_{B_r(x_i)}|u-c|\le Cr
 \left(|B_{2r}|^{-1}\int_{B_{2r}(x_i)}|\nabla u|^s\right)^{1/s}=o(r).$$ Write $\delta_r\to0$ for a common positive bound after division by $r$. Fix $a>0$ with $2a<\lambda|c|/2$. For small disjoint interior balls of equal radius $r$, replace $u$ in the first ball by its maximum with $c-2\delta_r r+a(r-|x-x_1|)$, and in the second by its minimum with $c+2\delta_r r-t(r-|x-x_2|)$, $t\in[a/2,2a]$. Both replacements match the original trace. Put $I=\int_{B_1}(1-|z|)\,dz$. After division by $r^{d+1}$ the integral gain in the first ball is $aI+O(\delta_r)$ and the loss in the second is $tI+O(\delta_r)$ uniformly in $t$, by scaling and the positive-part contraction. By continuity some $t$ balances them, giving $v\in V$.

Where changed, the new gradient magnitude is at most $2a<\lambda|v|$, so the positive-part cost cannot increase. But $\int(v^2-u^2)=\int[(v-c)^2-(u-c)^2]>0$: on the inner half of each ball $|v-c|\ge ar/5$ while throughout both balls $|u-c|\le\delta_r r$. Outside them the difference vanishes. Thus $F(v)<F(u)=0$, which is impossible. The plateau is null. The relaxation is exact also under the mean constraint.

# The Dirichlet ball

For $d\ge2$ put $L=j_{d-2,1}^2/(4R)$ and $\lambda=L/(d-1)$, where $j_{\nu,1}$ is the first positive zero of $J_\nu$. The regular radial function $$y(r)=r^{-(d-2)/2}J_{d-2}(2\sqrt{Lr})$$ is positive before its first zero $R$, and satisfies $-(r^{d-1}y')'=L r^{d-2}y$. Its limit at zero is positive. Integration gives $y'<0$ and $a=-y'/y\ge L/(d-1)=\lambda$ since $y$ decreases. The power series gives $a-\lambda=O(r)$ at the origin. For $v\ge0$, $p\in\mathbb R^d$, convexity in $|p|$ and the tangent at $|p|=av$ yield $$(|p|-\lambda v)_+^2-\lambda^2v^2
 \ge -2(a-\lambda)v e_r\cdot p-a^2v^2.$$ Apply this to $v$ the absolute value of a compactly supported smooth test and $p=\nabla v$. Integration by parts gives zero on the right, since the radial equation says $\operatorname{div}((a-\lambda)e_r)=a^2$. No origin term appears, and compact support avoids the singularity at $R$. Density gives $C_{B_R}\le1/(2\lambda)$. Conversely $y\in H_0^1(B_R)$ is Lipschitz and radial integration gives $$\int |y||\nabla y|=\tfrac{d-1}{2}\int y^2/r,\qquad
 \int|\nabla y|^2=L\int y^2/r.$$ Boundary terms vanish also at the origin for $d\ge2$. Hence $$C_{B_R}=\frac{2(d-1)R}{j_{d-2,1}^2}\qquad\text{(Dirichlet)}.$$ We give no analogous numerical constant for zero-mean balls or for rectangles.

# AI Usage

OpenAI Dot developed the relaxation, the two compensating variations and the radial calibration, and drafted the proof.

# AI Reviewers

An independent AI pass audited the compactness argument, Euler equation and local flux regularity, the removal of the plateau and the ball calibration at both endpoints. No human or formal verification is asserted.





Denzler, Jochen. 2004. “Opial’s Inequality for Zero-Area Constraint.” *Mathematical Inequalities & Applications* 7: 337–54. <https://doi.org/10.7153/mia-07-36>.





Yin, S. 2021. “Some Multidimensional Opial Type Inequalities.” *Journal of Mathematical Inequalities* 15. <https://doi.org/10.7153/jmi-2021-15-71>.




