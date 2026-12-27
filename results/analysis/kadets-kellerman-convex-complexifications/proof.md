::: slopquestion
Does every equivalent real norm on $\ell^\infty$ admit a complex strictly convex complexification? Does Theorem 1 remain true when complex strict convexity is replaced by complex local uniform convexity? (Translation and paraphrase of the Russian original; the broader classification in Problem 1 is not asserted.)
:::

The original authors' Theorem 1 gives complex strict convexity for any prescribed norm on a separable real space. Their specific construction need not be complex locally uniformly convex (Remark 2). Theorem 2 treats the usual sup norm on countable $\ell^\infty$, and norms with a suitable separable norming subspace. Neither answers the two clauses above, explicitly still listed as open in the 2022 survey [@survey]. We use an asymmetric variation of the standard rotation construction described in that survey.

::: theorem
**Theorem 1**. *Let $N$ be a real norm on $X$. If $X$ admits an equivalent strictly convex norm, then $N$ has a complex strictly convex, conjugation-invariant extension to $X_{\mathbb C}$. If $X$ admits an equivalent locally uniformly rotund (LUR) norm, then $N$ has a complex locally uniformly convex extension.*
:::

We follow the original circular-mean definitions. Complex strict convexity means that equality $$\frac1{2\pi}\int_0^{2\pi}P(z+e^{it}w)\,dt=P(z)$$ for $z\ne0$ forces $w=0$. Complex local uniform convexity means that convergence of the corresponding means for $w=w_j$ to $P(z)$ forces $P(w_j)\to0$.

::: proof
*Proof.* Scale the equivalent real strictly convex or LUR norm $M$ so that $M\le N$. Define $$F(x,y)=\sqrt{N(x)^2+M(y)^2},\qquad
 P(x+iy)=\max_\theta F(x\cos\theta-y\sin\theta,
                         x\sin\theta+y\cos\theta).$$ The angular maximum exists. The function $F$ is a real norm, so its rotated maximum is a real norm. Complex homogeneity follows by shifting $\theta$ under multiplication by phases. Conjugation preserves $P$ by changing $\theta$ to $-\theta$ and the sign of the second coordinate. Since $M\le N$, $P(x)=N(x)$ for real $x$. The choices $\theta=0,\pi/2$ and the triangle inequality give $$\max(N(x),N(y))\le P(x+iy)\le N(x)+N(y).$$ Thus completeness is preserved when applicable.

Fix $z\ne0$ and rotate it to a maximizing phase, writing $z=x+iy$. Set $A=N(x)$, $B=M(y)$, $C=(A^2+B^2)^{1/2}=P(z)>0$. Let $f,g$ be real norming functionals for the respective nonzero vectors and norms, and set a functional to zero if its vector is zero. Then $$\Lambda(s,t)=\big(Af(s)+Bg(t)\big)/C$$ supports $F$ at $(x,y)$, by the support inequalities and Cauchy--Schwarz. For $w=u+iv$, write $e^{it}w=a(t)+ib(t)$. The angular average of $\Lambda(x+a(t),y+b(t))$ equals $C$, and pointwise $$P(z+e^{it}w)\ge F(x+a(t),y+b(t))\ge
          \Lambda(x+a(t),y+b(t)).$$ If equality of circular means holds, all inequalities are equalities for all $t$ by continuity. In particular there is a number $\lambda(t)\ge0$ such that $$(N(x+a(t)),M(y+b(t)))=\lambda(t)(A,B).$$ If $A=0$ or $B=0$, one component of the perturbation vanishes for every angle, hence $u=v=0$. Otherwise $g(y+b(t))=M(y+b(t))$. Strict convexity of $M$ makes its $g$-exposed unit face the singleton $y/B$, so $y+b(t)=\lambda(t)y$ (including when $\lambda=0$). Taking $t=0,\pi/2$ gives $w=(\alpha+i\beta)y$ for real scalars. If $w\ne0$, rotate the perturbation to $i\rho y$ with $\rho>0$. The pair of norm lengths is then $(A,(1+\rho)B)$, not proportional to $(A,B)$, a contradiction.

For the local uniform assertion suppose the means for $w_j=u_j+iv_j$ approach $C$. The perturbations are bounded since $$P(w_j)=P\left(\frac1{2\pi}\int e^{-it}(z+e^{it}w_j)\,dt\right)
     \le \frac1{2\pi}\int P(z+e^{it}w_j)\,dt .$$ Write $e^{it}w_j=a_j(t)+ib_j(t)$. The nonnegative deficits $$D_j(t)=F(x+a_j(t),y+b_j(t))-\Lambda(x+a_j(t),y+b_j(t))$$ have integrals tending to zero and a common Lipschitz bound in $t$, and hence tend uniformly to zero. Define $$L_j(t)=(A_j(t),B_j(t))=(N(x+a_j(t)),M(y+b_j(t))),\quad e=(A,B)/C .$$ The Cauchy--Schwarz deficit $\|L_j\|_2-\langle e,L_j\rangle$ and the weighted sum of the two support deficits are separately nonnegative and at most $D_j$. Since $L_j$ is bounded, the identity $$\|L_j-\langle e,L_j\rangle e\|_2^2
  =(\|L_j\|_2-\langle e,L_j\rangle)(\|L_j\|_2+\langle e,L_j\rangle)$$ implies $L_j(t)=\lambda_j(t)(A,B)+o(1)$ uniformly, for bounded $\lambda_j(t)\ge0$. If $A=0$ or $B=0$, the same argument as before gives $P(w_j)\to0$.

For $A,B>0$, the $M$-support deficit $M(y+b_j(t))-g(y+b_j(t))$ tends uniformly to zero. A consequence of LUR at $y/B$ is that any bounded $q_j$ with $M(q_j)-g(q_j)\to0$ satisfies $$M\left(q_j-\frac{M(q_j)}B y\right)\to0.$$ Indeed along subsequences with $M(q_j)$ bounded below, the normalized $q_j/M(q_j)$ have unit norm and $g$-value tending to one, so their sums with $y/B$ have norms tending to two. The assertion follows by LUR; along subsequences with vanishing norm it is immediate. Apply it at $t=0,\pi/2$. Norm equivalence yields bounded real $\alpha_j,\beta_j$ with $u_j=\alpha_j y+o_N(1)$, $v_j=\beta_j y+o_N(1)$. If $w_j$ does not tend to zero, pass to a subsequence with $\rho_j=|\alpha_j+i\beta_j|\ge\epsilon>0$. Rotate at angles $t_j$ making the scalar $i\rho_j$. Then $a_j(t_j)=o_N(1)$, $b_j(t_j)=\rho_jy+o_N(1)$. Uniform proportionality forces $\lambda_j(t_j)\to1$ and hence $B_j(t_j)\to B$, whereas $B_j(t_j)=(1+\rho_j)B+o(1)$. Contradiction. ◻
:::

# Applications {#applications .unnumbered}

For countable $\ell^\infty$ the equivalent norm $$M_0(x)=\sqrt{\|x\|_\infty^2+\sum_{j=1}^\infty 2^{-j}x_j^2}$$ is strictly convex: equality in its triangle inequality requires equality in the Hilbert component, whose coordinate map is injective, so the nonzero vectors are positively proportional. Any given equivalent norm $N$ dominates a scaled copy of $M_0$. The theorem answers the named $\ell^\infty$ clause of Problem 1. It also gives a sufficient condition for other real spaces, not a classification.

Every separable real normed space has an equivalent real LUR norm, by the classical Kadec renorming theorem applied to its completion [@dgz]. For completeness, choose increasing finite-dimensional subspaces $F_j$ with dense union and a countable total family $f_j$ of real dual unit functionals on that completion. The norm $$M_0(x)^2=N(x)^2+\sum_{j\ge1}2^{-j}
             \big(d_N(x,F_j)^2+f_j(x)^2\big)$$ is equivalent. If $M_0(x_j)=M_0(x)=1$ and $M_0(x_j+x)\to2$, consider the Hilbert vectors consisting of $N$, the weighted distances, and the weighted signed evaluations. Coordinate subadditivity for the first two kinds and additivity for the last bound $M_0(x_j+x)$ by the norm of the sum of those Hilbert vectors. Hilbert LUR gives convergence of each distance and evaluation. For each $\epsilon>0$ choose $F_j$ with $d_N(x,F_j)<\epsilon$. The late sequence is within $2\epsilon$ of a bounded subset of $F_j$, so it is precompact. Any cluster point has the same total-family evaluations as $x$, thus equals $x$. This proves LUR. Applying our theorem now extends the given $N$, proving all of Problem 2.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent found the asymmetric rotation construction, derived the strict and local uniform arguments, and checked the original Russian article, the later restatement and priority sources. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the exact named scope, supporting-functional and proportionality arguments, uniform deficit estimates, moving phases, and real auxiliary renormings.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
