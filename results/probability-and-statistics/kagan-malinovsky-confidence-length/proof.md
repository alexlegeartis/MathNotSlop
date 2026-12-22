# Original question

In the natural exponential family $dF_\eta(x)=e^{\eta x-\psi(\eta)}\,dF_0(x)$, let $q_{n,\eta}(u)$ be the $u$-quantile of $T_n=\sum_{i=1}^{n}X_i$. For $a=\alpha/2$, $b=1-a$, Kagan and Malinovsky consider the exact equal-tailed confidence interval obtained by inverting $q_{n,\eta}(a)<T_n<q_{n,\eta}(b)$ (Kagan and Malinovsky 2012, 2013).

> “One expects that the mean length of (13) decreases monotonically in $n$.” *[Kagan and Malinovsky, §3, equation (13) (2012)](https://arxiv.org/pdf/1202.6427v3#page=9); journal publication, 2013.*



**Theorem 1**. *For every $0<\alpha<1$ and $M\ge1$, there is a mixture of four normal laws with equal positive variance such that, under its natural exponential family at parameter $0$, the mean lengths of the exact equal-tailed $1-\alpha$ intervals satisfy $L_1<L_2<\cdots<L_{M+1}<\infty$. The natural parameter space is all of $\mathbb R$.*



For the finite Gaussian mixtures used here, the CDF of $T_n$ at each fixed finite $t$ is strictly decreasing with $\eta$. Its derivative is $\operatorname{Cov}_{\eta}
(\mathbf1_{\{T_n\le t\}},T_n)<0$. The CDF tends to $1$ and $0$ at the respective parameter ends: all conditional normal means are shifted by $ns^2\eta$ for component variance $s^2$. Thus the inversion has finite, unique endpoints, and it has exact coverage since the CDF is continuous. At parameter zero, Tonelli’s theorem gives the mean length $$L_n=\int_{\mathbb R}H_n(\eta)\,d\eta,\qquad
 H_n(\eta)=\mathbb P_0\bigl(q_{n,\eta}(a)<T_n<q_{n,\eta}(b)\bigr).$$

# A local increase

First take the base variable $B+sG$, where $B$ is $\mathrm{Bernoulli}(p)$, $G$ is independent standard normal, and $(1-p)^{M+1}>b$. Its tilted quantiles are differentiable by positivity of the smooth density and the implicit function theorem. The acceptance probability is constant when the same parameter moves both the interval and the law. Differentiating this identity at zero gives $$H'_n(0)=-\mathbb E_0\!\left[
     (T_n-np)\mathbf1_{\{q_{n,0}(a)<T_n<q_{n,0}(b)\}}\right].$$ The term on the right is the fixed-interval derivative under the moving exponential-family law, with opposite sign. As $s\downarrow0$, both displayed quantiles tend to zero: the limiting binomial law has no negative mass and more than $b$ mass at zero. The accepted $T_n$ are therefore uniformly small, while their acceptance probability is $b-a$. Hence $H'_n(0)\to np(b-a)$ for $n\le M+1$.

Fix $s>0$ so small that each $D_n=H_{n+1}-H_n$, $1\le n\le M$, has $D_n'(0)>0$. Also $D_n(0)=0$, so a single sufficiently small $\epsilon>0$ gives $$\int_{-\epsilon/2}^{\epsilon} D_n(\eta)\,d\eta
  =\tfrac38 D_n'(0)\epsilon^2+o(\epsilon^2)>0
 \qquad(1\le n\le M).$$ The next step realizes these truncated integrals as limits of actual expected lengths without restricting the parameter space.

# From local to actual mean lengths

For $K>1$, take $X_K=U_K+sG$, with independent $G$ and location variable $U_K$ given by $$\begin{array}{c|rrrr}
 \text{location}&0&1&-K&K\\ \hline
 \text{unnormalized weight}&1-p&p&e^{-\epsilon K/2}&e^{-\epsilon K}.
 \end{array}$$ Under tilt $\eta$, multiply each location weight by $e^{\eta\,\mathrm{location}}$ and shift the Gaussian noise by $s^2\eta$. Let $H_{n,K}$ denote the new acceptance probability at true parameter zero.

At each $\eta\in(-\epsilon/2,\epsilon)$, the two distant location weights vanish as $K\to\infty$. The tilted $T_n$ laws converge in total variation, since the conditional Gaussians for the retained locations are unchanged. The quantiles converge by positivity of the limit density, and the true law at zero also converges in total variation. Thus $H_{n,K}(\eta)\to H_n(\eta)$ there. For fixed $\eta>\epsilon$, the tilted all-$K$ component has probability tending to one. The lower acceptance endpoint tends to $+\infty$, while the true laws remain tight, so $H_{n,K}(\eta)\to0$. The reflected argument applies for $\eta<-\epsilon/2$.

For domination, let $z_u$ be the standard normal $u$-quantile and $\Phi$ its CDF. Uniformly for $\eta\ge\epsilon+1$, the tilted all-$K$ component has mass at least $1-a/2$ for all sufficiently large $K$: the ratios of all other location weights to the $K$ weight decrease in $\eta$ and tend to zero at $\epsilon+1$. Its conditional $a/2$-quantile is $nK+ns^2\eta+s\sqrt n\,z_{a/2}$. The full tilted CDF there is at most $a/2+a/2=a$. Every true conditional mean of $T_n$ is at most $nK$. Hence on this half-line, $$H_{n,K}(\eta)\le1-\Phi(s\sqrt n\,\eta+z_{a/2}).$$ The all-$(-K)$ component similarly gives the bound $\Phi(s\sqrt n\,\eta+z_{1-a/2})$ for $\eta\le-\epsilon/2-1$. Both tails are integrable, and $H_{n,K}\le1$ on the intervening compact interval.

Dominated convergence now gives finite lengths with $$L_{n,K}\longrightarrow\int_{-\epsilon/2}^{\epsilon}H_n(\eta)\,d\eta .$$ The positive integral differences prove all the desired strict inequalities for one sufficiently large finite $K$.

# Related Work

Kagan and Malinovsky proved decreasing mean length in classical normal and gamma settings (Kagan and Malinovsky 2013). The counterexample concerns the precise general equal-tailed interval for the natural parameter; it says nothing about optimal-length confidence procedures or the validity of those special cases.

# AI Usage

OpenAI Dot developed the counterexample from the score derivative of the equal-tailed acceptance probability and used two rare Gaussian components to select the relevant tilt range.

# AI Reviewers

An independent OpenAI research agent checked the original interval, the local derivative and the full-parameter Gaussian tail domination that transfers the strict inequalities.





Kagan, Abram M., and Yaakov Malinovsky. 2012. “Monotonicity in the Sample Size of the Length of Classical Confidence Intervals.” <https://arxiv.org/abs/1202.6427v3>.





———. 2013. “Monotonicity in the Sample Size of the Length of Classical Confidence Intervals.” *Statistics & Probability Letters* 83 (1): 78–82. <https://doi.org/10.1016/j.spl.2012.08.025>.




