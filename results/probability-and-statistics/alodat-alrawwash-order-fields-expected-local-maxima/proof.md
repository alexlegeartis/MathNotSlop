# Question and related work

After discussing Gaussian fields, Alodat and Al-Rawwash (Alodat and Al-Rawwash 2013, 159) write:

> *So an open problem is the asymptotic formulas for the expected number of local maxima by the order statistics of random fields.*

Their results treat one-dimensional upcrossings. Expected Euler characteristics of conjunctions (Worsley and Friston 2000) and probabilities that several fields exceed a given height at the same point (Pham 2019) are different quantities. Our observable counts actual maxima, not connected components or Euler characteristics. We work in the smooth, nondegenerate Gaussian setting, in which the joint law of heights, gradients and Hessians is specified. We do not assert a universal non-Gaussian tail formula.

# Counting corners and smooth peaks

Let $X_1,\ldots,X_n$ be independent centered stationary Gaussian fields with $C^3$ sample paths on a neighborhood of a bounded box $Q\subset\mathbb R^d$, each with a nonsingular joint two-jet (using independent coordinates for a symmetric matrix). Write $\sigma_i^2=\operatorname{Var}X_i$, $\Lambda_i=\operatorname{Cov}(\nabla X_i)$, and $F_i,f_i$ for the value cdf and density. Let $N_r(u)$ count interior strict local maxima above $u$ of the $r$th largest field. Choose disjoint $J,H\subset\{1,\dots,n\}$ with $1\le k=|J|\le\min(r,d+1)$, $|H|=r-k$. These sets represent equal and strictly higher labels. Relabel $J$ as $\{1,\ldots,k\}$ within the definitions below. On the simplex $\Delta=\{\lambda_i>0,\sum_i\lambda_i=1\}$ use $d\lambda_1\cdots d\lambda_{k-1}$. Write $$g_i=\nabla X_i,\quad Z=\sum_{i\in J}\lambda_i g_i,\quad
 D=[g_1-g_k,\ldots,g_{k-1}-g_k],\quad T=\ker D^\top,$$ $$H_\lambda=\sum_{i\in J}\lambda_i\nabla^2X_i,\quad
 \Gamma=\sum_{i\in J}\lambda_i^2\Lambda_i,\quad
 C_\lambda=\sum_{i\in J}\lambda_i\Lambda_i/\sigma_i^2,\quad t=d-k+1 .$$ Restriction to $T$ means restriction of the bilinear form in an orthonormal basis. Empty determinants and zero-dimensional negativity count as one; a point simplex has mass one. Define $$\begin{aligned}
 K_J(x,\lambda)&=\frac{\mathbb E[\det(D^\top D)|\det(H_\lambda|_T)|
 \mathbf 1_{\{H_\lambda|_T<0\}}\mid Z=0,\ X_i=x\ (i\in J)]}
 {(2\pi)^{d/2}\sqrt{\det\Gamma}},\\
 K_J^0(\lambda)&=\frac{\mathbb E[\det(D^\top D)\det(C_\lambda|_T)\mid Z=0]}
 {(2\pi)^{d/2}\sqrt{\det\Gamma}} .
\end{aligned}$$



**Theorem 1**. *The contribution of $(J,H)$ to $\mathbb E N_r(u)$ is exactly $$\label{eq:k}
 |Q|\int_u^\infty\!\left[\int_\Delta K_J(x,\lambda)\,d\lambda\right]
 \prod_{j\in J}f_j(x)\prod_{h\in H}(1-F_h(x))
 \prod_{\ell\notin J\cup H}F_\ell(x)\,dx .$$ As $u\to\infty$ it is equivalent to $$\frac{|Q|}{(2\pi)^{r/2}S_I}
 \frac{\prod_{h\in H}\sigma_h}{\prod_{j\in J}\sigma_j}
 \left(\int_\Delta K_J^0(\lambda)d\lambda\right)
 u^{d-r}e^{-S_Iu^2/2},\qquad S_I=\sum_{i\in I}\sigma_i^{-2},\quad I=J\cup H.$$ Sum over all such pairs; pairs with minimum $S_I$ suffice for the equivalent.*





*Proof.* At a $k$-fold tie take normal coordinates $v=(X_1-X_k,\ldots,X_{k-1}-X_k)$ and tangential coordinates $z$. The tied value restricted to $v=0$ must be critical at a maximum. Equivalently there is a unique affine vector $\lambda$, initially signed, with $Z=0$: the difference gradients have rank $k-1$ and the common tangential derivative vanishes. Let $s$ be the ascending rank among the tied fields. In these coordinates the selected order statistic is $$\sum_i\lambda_i X_i+\operatorname{ord}_s(v_1,\ldots,v_{k-1},0)
       -\sum_{j<k}\lambda_jv_j.$$ The smooth first term is critical. Hence $\operatorname{ord}_s(w)\le\lambda\cdot w$ for every $w\in\mathbb R^k$, by adding a common translation to make the last coordinate zero. If $s>1$, setting $w=-e_j$ forces all $\lambda_j\le0$, impossible. If $s=1$, the inequality says all $\lambda_j\ge0$. Generically none vanishes. Exactly $r-k$ labels are strictly higher. Conversely positive $\lambda$ makes the transverse drop at least $c|v|$, while $H_\lambda|_T<0$ gives a tangential drop $c'|z|^2$. The smooth error gained on moving from $(0,z)$ to $(v,z)$ is $O((|z|+|v|)|v|)$, so this is a strict maximum. By generic nonsingularity of the tangential Hessian the sign condition is also necessary.

For genericity, a $(d+2)$-fold tie has codimension $d+1$. For $k\le d+1$ the tie plus rank failure of $D$ has codimension at least $(k-1)+(d-k+2)=d+1$. With full rank, tangent-gradient zero adds $t$ independent conditions to the tie; a zero affine coefficient, or singular restricted Hessian when $t>0$, imposes at least one more condition. Stratify the rank sets by rank. On a small spatial ball regress each field on its two-jet at the center: the derivative from the Gaussian conditioning parameters to the two-jet remains onto by continuity. Conditional on the residual, parametric transversality excludes all the listed strata of codimension greater than $d$. Take a countable cover.

Use the first-moment marked Kac–Rice formula (Azaïs and Wschebor 2009) for $(v,Z)=0$ on $Q^\circ\times\Delta$. At a zero the Jacobian has blocks $$\begin{pmatrix}D^\top&0\\ H_\lambda&D\end{pmatrix}.$$ An orthonormal normal/tangent decomposition gives its absolute determinant as $$\det(D^\top D)|\det(H_\lambda|_T)|.$$ Stationarity makes values independent of gradients, and $Z$ has covariance $\Gamma$. Changing tied heights to differences and shared reference height has unit Jacobian. Adding the signs of the other labels and the negative-Hessian mark now gives <a href="#eq:k" data-reference-type="eqref" data-reference="eq:k">[eq:k]</a>. Exhaust the open simplex by compacta. Gaussian moments stay bounded uniformly on its closure because $\sum_i\lambda_i^2\ge1/k$.

At shared height $x$, $H_\lambda=-x C_\lambda+W_\lambda$ where the centered Gaussian remainder has uniformly bounded moments and is independent of gradients: odd derivatives at zero of the even stationary covariance vanish. The least eigenvalue of $C_\lambda$ is uniformly positive. Consequently $x^{-t}K_J(x,\lambda)\to K_J^0(\lambda)$ uniformly: on $\|W_\lambda\|<c x$ the restricted Hessian is negative and scaled determinants differ by $O((1+\|W_\lambda\|)^d/x)$; the remaining Gaussian tail is negligible. The conditional gradient differences are nondegenerate, so the limiting integral is positive. Mills’ formula leaves an integrand proportional to $x^{t-(r-k)}e^{-S_Ix^2/2}$; integration gives the result. On each positive-dimensional boundary face the tangential count has the same exponential factor with lower dimension; at vertices use fixed-point tails. Thus relative maxima on the closed box have the same leading term. ◻



# Identical standardized fields

For $\sigma_i=1$, $\Lambda_i=\Lambda$, we obtain $$\mathbb E N_r(u)\sim |Q|\sqrt{\det\Lambda}\binom{n}{r}
 (2\pi)^{-(d+r)/2} A_{d,r}\,u^{d-r}e^{-ru^2/2}.$$ Whiten space by $\Lambda^{1/2}$, so $C_\lambda=I$. Given $Z=0$, the rows of $D$ are independent Gaussian vectors with common covariance of determinant $1/\sum_i\lambda_i^2$ (take the Schur complement in the unit-determinant transformation to differences and weighted average). Cauchy–Binet gives $\mathbb E[\det(D^\top D)\mid Z=0]=d!/\big((d-k+1)!\sum_i\lambda_i^2\big)$. Hence $$A_{d,r}=\frac1r\sum_{k=1}^{\min(r,d+1)}\binom{r}{k}
 \frac{d!}{(d-k+1)!}\int_{\Delta_{k-1}}\left(\sum_i\lambda_i^2\right)^{-(d+2)/2}d\lambda .$$ In particular every tie multiplicity in this sum has positive leading weight. For comparison with the conjunction probability let $J(z)=\int_0^\infty e^{-y^2+zy}dy$ and $m=d+2-k$. In a $k$-fold integral set $y_i=s\lambda_i$ and integrate in $s$: the simplex integral equals $2m![z^m]J(z)^k/\Gamma(1+d/2)$. Using $2J'=1+zJ$ and the binomial theorem gives $$A_{d,r}=\frac{d![z^d](1+zJ(z))^r}{\Gamma(1+d/2)}
 =\Gamma((d+1)/2)\Gamma(1/2)^{r-1}
 \sum_{\substack{h_1+\cdots+h_r=d\\h_i\ge0}}\prod_i
 \Gamma((h_i+1)/2)^{-1}$$ by gamma duplication. The last expression is Pham’s coefficient for a *conjunction exceedance probability* (Pham 2019); it is not a new coefficient for that observable. For $r=1$ the formula reduces to the usual single-field peak equivalent.

#### Independent random sample size.

For iid fields and an independent finite integer $N$, condition on $N$, with zero count when $N<r$. At fixed rank $r$ from the top, summing <a href="#eq:k" data-reference-type="eqref" data-reference="eq:k">[eq:k]</a> replaces $\binom{n}{r}\Phi(x)^{n-r}$ by $G^{(r)}(\Phi(x))/r!$, $G(z)=\mathbb E z^N$. In particular the equivalent above uses $\mathbb E\binom{N}{r}$ if it is positive and finite. For fixed ascending rank $i$, let $n_0$ be the least $n\ge i$ of positive mass. The leading term is $\Pr(N=n_0)$ times the fixed-$n_0$ equivalent at $r=n_0-i+1$, without a moment condition: for each $k$ the weight of the labels after conditioning is proportional to $G^{(i+k-1)}(1-\Phi(x))\Phi(x)^{i-1}\phi(x)^k$. Expand the derivative at zero; all larger $n$ have a strictly faster Gaussian exponential. Only $k\le d+1$ terms occur.

# AI Usage

OpenAI Dot developed the tie-stratum count and its high-level asymptotic and checked the constant against the conjunction literature.

# AI Reviewers

A separate Dot audit reviewed the local minimum criterion among tied fields, the marked square-system Jacobian, powers and constants in the asymptotic, Pham’s prior probability coefficient, and the scopes for iid fields and random sample size. No human or proof-assistant review is claimed.





Alodat, M. T., and M. Al-Rawwash. 2013. “Upcrossing Rates for Order Statistics Processes.” *Austrian Journal of Statistics* 42 (3): 149–60. <https://doi.org/10.17713/ajs.v42i3.151>.





Azaïs, Jean-Marc, and Mario Wschebor. 2009. *Level Sets and Extrema of Random Processes and Fields*. Wiley. <https://doi.org/10.1002/9780470434642>.





Pham, Viet-Hung. 2019. “Asymptotic Formula for the Conjunction Probability of Smooth Stationary Gaussian Fields.” <https://arxiv.org/abs/1909.07090>.





Worsley, K. J., and K. J. Friston. 2000. “A Test for a Conjunction.” *Statistics & Probability Letters* 47: 135–40. <https://doi.org/10.1016/S0167-7152(99)00149-2>.




