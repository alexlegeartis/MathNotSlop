::: slopquestion
Can the normwise error allowing all four perturbation blocks in an equality-constrained least-squares problem be evaluated explicitly?
:::

# The normwise error

For a proposed solution $y\in\mathbb R^n$, data $A\in\mathbb R^{m\times n}$, $B\in\mathbb R^{p\times n}$, $b\in\mathbb R^m$, $d\in\mathbb R^p$ ($m,p\ge1$), consider $$\min_{Bx=d}\|b-Ax\|_2.$$ Stack $C=(A^\top,B^\top)^\top$, $z=(b^\top,d^\top)^\top$, $r=z-Cy$, and let $[\Delta C,\Delta z]$ be the perturbation matrix. For any norm $W$ on this matrix space let $\beta_*$ be the infimum of $\|[\Delta C,\Delta z]\|_W$ over perturbations for which $y$ minimizes the perturbed problem. Denote the norm dual by $W^*$ with the Frobenius pairing. We use the infimum because the perturbation set need not be closed.

For zero perturbed residual the exact minimum is $$\beta_0=\sup_{\zeta\ne0}
 \frac{|\zeta^\top r|}{\|[-\zeta y^\top,\zeta]\|_{W^*}}.$$ This is the polar gauge of the image of the norm unit ball under $[\Delta C,\Delta z]\mapsto\Delta z-\Delta Cy$.

Otherwise write $V=(v,0)$ with $\|v\|=1$, and the perturbed residual as $\gamma V$. By the normal equations [@ch Lemma 4.1], the minimizer condition is equivalent to $C'^\top w=0$ for $w=(sv,t)$ with $s>0$ and $s^2+\|t\|^2=1$, where primes denote perturbed data. Indeed, the residual belongs to the unconstrained block and $A'^\top v$ must be in the range of $B'^\top$. For fixed $V,w$, let $P_V=I-VV^\top$. The distance to the joint linear constraints $C'^\top w=0$, $P_V(z'-C'y)=0$ is $$g(V,w)=\sup_{\substack{\xi\in\mathbb R^n,\ \zeta\perp V\\(\xi,\zeta)\ne(0,0)}}
 \frac{|\xi^\top C^\top w+\zeta^\top r|}
 {\|[w\xi^\top-\zeta y^\top,\zeta]\|_{W^*}} .$$ Here zero-over-zero is interpreted as zero. The formula follows by pairing the two linear constraints with the multipliers and applying the same polar gauge; all right-hand sides lie in the corresponding image since zero perturbed data are feasible.

We may compactify the parameter domain to $s\ge0$ without changing the infimum. For $s=0$, one has $B'^\top t=0$, $\|t\|=1$. For any $s'>0$ tending to zero, replace $$B'_{s'}=B'-\frac{s'}{\sqrt{1-s'^2}}t v^\top A',
 \qquad d'_{s'}=B'_{s'}y.$$ Keep $A',b'$ fixed. The resulting data tend to the original limiting data and satisfy the normal equations with $(s'v,\sqrt{1-s'^2}t)$; the residual is unchanged. Therefore $$\beta_*=\min\left\{\beta_0,\ \min_{\substack{\|v\|=1,\ s\ge0\\s^2+\|t\|^2=1}}g((v,0),(sv,t))\right\}.$$ The joint compact minimum is attained because parameters are compact, the perturbation cost is bounded by the cost of zero perturbed data, and the linear constraints depend continuously on the parameters. Boundary perturbations can be made genuinely feasible by the preceding repair. For standard computable norms this is a compact optimization over only two unit directions and linear norm subproblems; in particular, for the weighted maximum norm in Eq. (4.7) of [@ch], its dual uses the weighted sum of nuclear and vector norms.

For clarity, $g$ is Lipschitz on its compact parameter domain. If $a\|H\|_F\le\|H\|_W\le b_0\|H\|_F$, all optimal perturbed data are bounded uniformly in Frobenius norm by $K_0=\|[C,z]\|_F+\|[C,z]\|_W/a$. For new unit vectors $w',V'$, take an orthogonal $Q$ mapping $w$ to $w'$ with $\|Q-I\|_2=\|w-w'\|$. From feasible $C',z'=C'y+\gamma V$ form $C''=QC'$ and $z''=C''y+\gamma V'$. These are feasible for $w',V'$ and the additional cost is bounded by $b_0 K_0(1+\|y\|)(\|w-w'\|+\|V-V'\|)$. Exchange the directions for the reverse inequality. Thus finite nets give certified global approximation using the linear norm subproblems.

# A two-scalar eigenvalue formula

For the aggregate weighted Frobenius norm $$\|[\Delta C,\Delta z]\|_W^2=\|\Delta C\|_F^2+\theta^2\|\Delta z\|_2^2
 \quad(\theta>0),$$ put $$\begin{gathered}
 c=\frac{\theta^2}{1+\theta^2\|y\|^2},\qquad
 K=CC^\top+\theta^2zz^\top-c rr^\top,\\
 J=\operatorname{diag}(I_m,-I_p),\qquad
 D_s=\operatorname{diag}(sI_m,\sqrt{1-s^2}I_p),\\
 a_s=\theta^2s^2+c(1-s^2),\qquad
 \ell_s=sD_s(\theta^2z-cr)+c\binom{r_A}{0},\\
 M_s=D_sKD_s-\ell_s\ell_s^\top/a_s .
\end{gathered}$$ Then $$\boxed{\displaystyle
 \beta_*^2=c\|r\|^2+
 \min\left\{0,\ \min_{0\le s\le1}\max_{\eta\in\mathbb R}
 2\lambda_{\min}(M_s+\eta J)\right\}.}$$

To prove this, fix $V,w,\gamma$ as above. Write $C'=P_wC+E_\perp$ with $P_w=I-ww^\top$ and $w^\top E_\perp=0$. From $z'=C'y+\gamma V$ the squared cost is $$\|C^\top w\|^2+\|E_\perp\|_F^2+
 \theta^2(\gamma s-z^\top w)^2+
 \theta^2\|E_\perp y-P_w(r-\gamma V)\|^2.$$ For $h=P_w(r-\gamma V)$, the minimization in $E_\perp$ has optimizer $ch y^\top$ and cost $c\|h\|^2$. The remaining quadratic in $\gamma$ has coefficient $a_s$ and linear coefficient $-2L$, where $$L=\theta^2 s z^\top w+c(r^\top V-sr^\top w).$$ Its constant is $c\|r\|^2+w^\top Kw$. Write $w=D_sh_0$ with $h_0=(v,u)$, $\|u\|=\|v\|=1$. Then $L=\ell_s^\top h_0$, and minimization in $\gamma$ yields $c\|r\|^2+h_0^\top M_sh_0$. Independently, the zero-residual case gives $\beta_0^2=c\|r\|^2$.

For fixed $s$ minimize $h_0^\top M_sh_0$ over the two unit blocks. The semidefinite relaxation has a variable $Z\succeq0$ with block traces one on each block. It is exact: an extreme feasible $Z=YY^\top$ of rank $r\ge2$ would have a nonzero symmetric $r\times r$ perturbation in the kernel of both trace constraints (the dimension is at least three). For sufficiently small positive and negative perturbations of the identity inside $Y(I\pm\varepsilon U)Y^\top$, this contradicts extremality. Compactness supplies a minimizing extreme point, hence rank one.

The strictly feasible primal and dual problems give by semidefinite duality the maximum of $\lambda_A+\lambda_B$ subject to $M_s-\lambda_A P_A-\lambda_B P_B\succeq0$, where $P_A,P_B$ are the block projections. On substituting $\lambda_A=\lambda-\eta$, $\lambda_B=\lambda+\eta$, this is exactly $2\max_\eta\lambda_{\min}(M_s+\eta J)$. The inner maximum can be restricted to $|\eta|\le2\|M_s\|_2$, since testing on the opposite block bounds the least eigenvalue by $\|M_s\|_2-|\eta|$. At $\eta=0$ its value is at least $-\|M_s\|_2$. This proves (2). The scalar maximization is concave, and the outer scalar minimization is bounded; parametrizing $s=\sin\phi$, $\phi\in[0,\pi/2]$, all matrix entries are Lipschitz on the compact interval (the denominator $a_s\ge c>0$). Eigenvalue perturbation bounds therefore yield certified grid approximation to arbitrary accuracy, without any matrix perturbation search.

# Nonattainment

Take $m=p=1$, $n=2$, $y=0$, $A=(2,0)$, $B=(0,1)$, $b=2$, $d=0$ and $\theta=1$. If a feasible perturbation has $b'=0$, its cost is at least two. Otherwise the normal equations imply that $A'$ is in the span of $B'$, hence $C'$ has rank at most one. The Frobenius distance from $\operatorname{diag}(2,1)$ to rank at most one is one, with unique closest stack $\operatorname{diag}(2,0)$: the error from projecting both rows onto any common direction $u$ is $1+3u_2^2$. But the closest stack, with the original right-hand side, has $B'=0$ and $A'^\top b'\ne0$, so it is infeasible. On the other hand, taking $B'=(\delta,0)$ and keeping all other data unchanged makes $y=0$ a minimizer for any nonzero $\delta$, at cost $\sqrt{1+\delta^2}\to1$. Thus the infimum is one but there is no minimizing perturbation.

We address the full four-block normwise problem of [@ch]; it is distinct from a fixed-constraint upper estimate or a linearized backward error. No post-perturbation uniqueness assumption or polynomial-time exact arithmetic claim is made.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the normalized-multiplier compactification, exact norm dual, rank-one two-constraint semidefinite reduction and nonattainment example. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source question, normal equations including rank deficiency, compactification, Frobenius minimization and rank-one dual, and nonattainment.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
