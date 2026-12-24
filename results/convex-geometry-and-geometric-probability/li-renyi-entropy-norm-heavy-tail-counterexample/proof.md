# The question

Write $p_Z$ for the density of a real-valued variable $Z$ and, at order $0<q<1$, put $$H_q(Z)=\exp h_q(Z)=
  \left(\int_{\mathbb R}p_Z(t)^q\,dt\right)^{1/(1-q)}.$$ It satisfies $H_q(bZ)=|b|H_q(Z)$ for $b\ne0$. For an $\mathbb R^n$-valued variable $\mathbf X$, Li [@li17 Conjectures 3.1 and 3.4] conjectured that $v\mapsto H_q(v\cdot\mathbf X)$, with value zero at $v=0$, is a norm for every order $q\in[0,\infty]$ and every $\kappa$-concave law (in particular, in the centrally symmetric case). In the equivalent geometric formulation the cross-section body $C_{q-1}(f)$, with radial function $1/H_q(v\cdot\mathbf X)$ for unit $v$, should be a symmetric convex body for every symmetric $s$-concave probability density $f$ with $s\ge-1/n$. We use the convention of Li's 2017 preprint, which differs by one in the order of the cross-section body.

The log-concave case and the uniform symmetric convex-body case are covered by the affirmative theorems announced by Kominers [@kominers26 Theorems 1.1 and 1.3]; our examples do not concern those cases. Kominers' final section explicitly reposes the question for weaker concavity when all projected entropies are finite. The following result excludes the entire order range $(0,1)$ from any universal affirmative conclusion over that wider class.

::: theorem
For every fixed $q\in(0,1)$ there exists an $\mathbb R^2$-valued, centrally symmetric, $\kappa$-concave random vector $\mathbf X=(X,Y)$ with a strictly positive density on $\mathbb R^2$ and $\kappa<0$, such that $H_q(v\cdot\mathbf X)$ is positive and finite for every $v\ne0$, but is not a norm. In fact, after suitable positive coordinate scalings $U,V$ of $X,Y$, $$H_q(U)=H_q(V)=1,\qquad H_q(U+V)>2.$$ Thus Li's cross-section body $C_{q-1}(f)$ need not be convex.
:::

# An anisotropic family

Fix $0<q<1$. Choose $a>1$ sufficiently close to $1$ that $$r_0=\frac1q+\frac1a>2.$$ For $r>r_0$ close to $r_0$, let $(X_r,Y_r)$ have density $$f_r(x,y)=C_r(1+|x|+|y|^a)^{-r},$$ where $C_r$ normalizes its integral. The integrals are finite already at $r=r_0$, since $r_0>1+1/a$; by dominated convergence $C_r\to C_{r_0}>0$. These densities are even and $s_0$-concave, with the single fixed parameter $s_0=-1/r_0\in(-1/2,0)$: the power $f_r^{s_0}$ is a positive constant times the convex function $(1+|x|+|y|^a)^{r/r_0}$. By the usual density--measure concavity relation [@li17 Section 3.1], the laws are $\kappa$-concave for $\kappa=s_0/(1+2s_0)<0$.

Scaling the integral in $y$ and integrating directly in $x$ give respectively $$p_{X_r}(x)=A_r(1+|x|)^{-\beta_r},
 \quad \beta_r=r-\frac1a,\quad A_r=\frac{\beta_r-1}{2},
 \qquad
 p_{Y_r}(y)=B_r(1+|y|^a)^{-(r-1)},
 \quad B_r=\frac{2C_r}{r-1}.$$ Here $q\beta_r>1$ tends to $1$ as $r\downarrow r_0$, whereas $$qa(r_0-1)=q+a(1-q)>1.$$ Hence both marginal $q$-integrals are finite for $r>r_0$. Set $$c_r=H_q(X_r)^{-1},\qquad d_r=H_q(Y_r)^{-1},\qquad
 W_r=c_rX_r+d_rY_r.$$ The exact integral $\int p_{X_r}^q=2A_r^q/(q\beta_r-1)$ shows that $c_r\to0$ polynomially in $r-r_0$, in particular $(r-r_0)|\log c_r|\to0$. In contrast, dominated convergence gives $d_r\to d_0\in(0,\infty)$.

# Two disjoint contributions

First consider a bounded interval $[-M,M]$. For each fixed $t$, $$p_{W_r}(t)=\frac{C_r}{d_r}\int_{\mathbb R}
 \left(1+|x|+\left|\frac{t-c_rx}{d_r}\right|^a\right)^{-r}\,dx
 \longrightarrow p_{d_0Y_{r_0}}(t).$$ This follows by dominated convergence with bound a constant times $(1+|x|)^{-r_0}$. Fatou's lemma therefore gives $$\liminf_{r\downarrow r_0}\int_{-M}^M p_{W_r}(t)^q\,dt
 \ge \int_{-M}^M p_{d_0Y_{r_0}}(t)^q\,dt.$$ As $M\to\infty$, the last integral tends to one, by the definition of $d_0$.

For the remote tails write $c=c_r$, $d=d_r$, and substitute $y=(t/c)^{1/a}z$ into the density of $W_r$ at $t>0$. Define $$J_r(b,\delta)=\int_{\mathbb R}
   (b+|1-\delta z|+|z|^a)^{-r}\,dz.$$ The resulting formulas are $$\begin{split}
 p_{W_r}(t)&=\frac{C_r}{c}(t/c)^{-\beta_r}
 J_r(c/t,dc^{-1/a}t^{1/a-1}),\\
 p_{cX_r}(t)&=\frac{C_r}{c}(t/c)^{-\beta_r}J_r(c/t,0).
 \end{split}$$ Choose $L>1/(a-1)$. For $t\ge c^{-L}$ we have $$\delta=dc^{-1/a}t^{1/a-1}
 \le d c^{(L(a-1)-1)/a}\longrightarrow0$$ uniformly. In this region $J_r(c/t,\delta)\ge(1-o(1))J_r(c/t,0)$ uniformly in $t$. Indeed, on $|z|\le T$ the integrand is at least $(1+\delta T)^{-r}$ times the integrand with $\delta=0$. The omitted baseline tail is at most $2\int_T^\infty z^{-ar_0}\,dz$ for $T\ge1$, while the full baseline integral is bounded below by $2\cdot3^{-(r_0+1)}$ by restricting to $|z|\le1$. First fix $T$ and let $r\downarrow r_0$, then let $T\to\infty$. Symmetry gives the same conclusion on the negative tail.

The marginal's normalization gives the exact tail fraction $$\int_{|t|\ge c^{-L}}p_{cX_r}(t)^q\,dt
   = (1+c^{-(L+1)})^{1-q\beta_r}\longrightarrow 1,$$ using $(q\beta_r-1)|\log c|\to0$. Consequently $$\liminf_{r\downarrow r_0}\int_{|t|\ge c^{-L}}p_{W_r}(t)^q\,dt\ge1.$$ For every fixed $M$, the core and the remote regions are disjoint eventually. Combining and taking $M\to\infty$ proves $$\liminf_{r\downarrow r_0}\int_{\mathbb R}p_{W_r}(t)^q\,dt\ge2.$$ Since $2^{1-q}<2$, for $r>r_0$ sufficiently close we obtain $$H_q(W_r)>2=H_q(c_rX_r)+H_q(d_rY_r).$$

Finally, every nonzero projected entropy is finite. For the pure $Y_r$ axis this follows from its marginal formula. For any $c'X_r+d'Y_r$ with $c'\ne0$, coordinate symmetry lets us assume $c'>0$, $d'\ge0$. The same expression using $J_r(t^{-1}c',d'(c')^{-1/a}t^{1/a-1})$ gives density $O(t^{-\beta_r})$ at infinity: eventually $\delta\le1/2$, the bracket is at least $1/2$ on $|z|\le1$ and at least $|z|^a$ outside. Its density is bounded everywhere by $(C_r/c')\int(1+|y|^a)^{-r}dy$. Thus the density has a finite positive $q$-integral. This completes the proof of the theorem. In the geometric formulation, the vectors $(c_r,0),(0,d_r)$ belong to the cross-section body's unit-radius gauge level, but their midpoint does not.

# Scope

The examples use dependence between the coordinates; no independent-variable entropy power inequality is being refuted. The parameter $s_0<0$ depends on $q$, and the theorem does not classify orders for a prescribed concavity parameter or for $q\ge1$. In particular the older Gardner--Giannopoulos conjecture for uniform symmetric convex bodies is a distinct, narrower assertion. Li's stronger Conjecture 3.2, convexity of entropy itself along equal-entropy interpolation, is already refuted by the Gaussian example in [@kominers26 Section 9.3]; our norm failure gives the stronger strict midpoint excess, not a separate new resolution of that conjecture.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot identified the original question and developed the anisotropic heavy-tail family, the core--tail proof, and this note.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the primary conjecture and the 2026 priority distinctions, the concavity parameters, normalization, tail estimates, finiteness of all projected entropies, and the strict triangle inequality violation.
