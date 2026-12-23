# Question and counterexample

$P_\lambda(t)=\prod_i(1-e^{-\lambda_i t})$ for the maximum of independent exponential lifetimes with rates $\lambda_i>0$. $\lambda\prec\theta$ here means the vectors have equal sums and $\sum_{i=1}^k\lambda_i\ge\sum_{i=1}^k\theta_i$ for each $k$, both sorted increasingly. $X_\lambda\preceq_* X_\theta$ means $R(t)=P_\theta^{-1}(P_\lambda(t))/t$ is nondecreasing. All CDFs are strictly increasing on positive times.

> *Numerical experiments suggest that $X\le_*Y$ may hold whenever $(\lambda_1,\ldots,\lambda_n)\prec(\theta_1,\ldots,\theta_n)$.* (Arab, Hadjikyriakou, and Oliveira 2019, Remark 13, p. 7)

The journal version refers specifically to systems with more than three component types (Arab, Hadjikyriakou, and Oliveira 2021, Remark 3.3).



**Theorem 1**. *For every $n\ge3$ there are $\lambda\prec\theta$ whose maxima are incomparable in star-transform order. This happens on a relatively open set of equal-total four-component pairs with all eight rates distinct.*





*Proof.* Write $A=\prod_i\lambda_i,\ B=\prod_i\theta_i,\ S=\sum_i\lambda_i=\sum_i\theta_i,\ c=(A/B)^{1/n}$. At the lower end $P_\lambda(t)=A t^n(1-St/2+O(t^2))$. Comparing coefficients (the positive analytic nth root has nonzero first derivative, so the analytic inverse exists) gives $$R(t)=c+\frac{S}{2n}c(c-1)t+O(t^2).$$ At infinity $1-P_\lambda(t)\sim m_\lambda e^{-\lambda_1t}$, with $m_\lambda$ the multiplicity of the least rate, hence $R(\infty)=\lambda_1/\theta_1$. Nontrivial majorization and strict concavity of log imply $c>1$, so $R$ increases initially. If $\lambda_1/\theta_1<c$, it cannot be nondecreasing either. The reverse star order would mean $R$ is nonincreasing (reciprocal after the increasing change $u=P_\theta^{-1}P_\lambda(t)$), so the laws are incomparable. For $n=3$ take $(1,3,4)\prec(1,2,5)$; append equal rates larger than 5 on each side for every $n>3$. A strict example with all eight rate values distinct and every proper majorization inequality strict is $$(101,300,399,500)\prec(100,200,400,600).$$ There $A/B>5/4>(101/100)^4$. Strict inequalities persist on an open set relative to equal sums. Thus no equality of minimum rates, or of any corresponding rates, is responsible for the failure. ◻



# Crossings at separated time scales



**Theorem 2**. *For any $k\ge2$ and signs $\sigma_1,\ldots,\sigma_k\in\{-1,+1\}$ there are two strictly majorization-ordered vectors of $k+1$ different integer rates each, and a single scale $c=8$, such that $\operatorname{sign}(P_\lambda(t_j)-P_\theta(c t_j))=\sigma_j$ at decreasing positive $t_1>\cdots>t_k$.*





*Proof.* Set $\theta_i=T^i$, choose $r_1=c2^{\sigma_1}$, $r_i=c2^{\sigma_i-\sigma_{i-1}}$ for $2\le i\le k$, and $\lambda_i=r_i\theta_i$ for $i\le k$. Set $\lambda_{k+1}=\theta_{k+1}-\sum_{i\le k}(r_i-1)\theta_i$. For large integer $T$ all vectors positive and strictly sorted, every proper prefix sum of $\lambda$ exceeds that of $\theta$, and their totals are equal. At $t_j=T^{-(j+1/2)}$ the first $j$ factors are in the linear regime and all later factors tend to one as $T\to\infty$, including the balancing final rate. Therefore the CDF ratio tends to $\prod_{i\le j}r_i/c^j=2^{\sigma_j}$. One fixed sufficiently large $T$ works for all $j$. ◻



This realizes arbitrarily many reversals of scaled CDF comparison, so the one-crossing proof in two dimensions fails without any uniform replacement bound independent of number of components.

# When every subsystem is ordered

Pair components in increasing order $\lambda_1\le\cdots\le\lambda_n,\ \theta_1\le\cdots\le\theta_n$.



**Theorem 3**. *The following are equivalent:*

1.  *$\theta_i/\lambda_i$ is nondecreasing in $i$.*

2.  *$X_\lambda\preceq_* X_\theta$ holds on every corresponding subcollection, allowing any positive replication counts of its components (independent copies).*

3.  *It holds for every adjacent two-component subsystem with one copy each.*



All are scale invariant, with no additive equal-sum hypothesis. They are not claimed necessary for a particular whole-system comparison without deletion.



*Proof.* For (1) $\Rightarrow$ (2), interpolate $\beta_i(s)=\lambda_i\exp(s v_i)$, $v_i=\log(\theta_i/\lambda_i)$, $0\le s\le1$. For any selection and multiplicities $w_i$, the quantile $x_s(p)$ obeys $\sum_i w_i\log(1-\exp(-\beta_i(s)x_s))=\log p$. Differentiating gives $$\partial_s\log x_s(p)=-\sum_i \pi_i v_i,\qquad
 \pi_i=\frac{w_i a(\beta_i(s)x_s)}{\sum_jw_j a(\beta_j(s)x_s)},\qquad a(z)=\frac{z}{e^z-1}.$$ As $x$ increases the derivative of $\sum\pi_i v_i$ with respect to $\log x$ equals $\operatorname{Cov}_{\pi}(v_i,b(\beta_i(s)x))$ where $b(z)=z a'(z)/a(z)=1-z/(1-e^{-z})$ is decreasing: $e^z>1+z$. The interpolated rates remain sorted, since each is the geometric interpolation of sorted endpoints. The covariance of oppositely sorted lists is nonpositive. Hence $\partial_s\log x_s(p)$ is nondecreasing in $p$. Integration gives nondecreasing $x_1(p)/x_0(p)$. The implication (2) $\Rightarrow$ (3) is immediate. Under (3), the endpoint necessity $\sqrt{\lambda_i\lambda_{i+1}/(\theta_i\theta_{i+1})}\le\lambda_i/\theta_i$ on each pair gives (1). ◻



# Related Work

Kochar and Xu (Kochar and Xu 2011) gave positive comparisons in two-type multiple-outlier models. Arab, Hadjikyriakou and Oliveira (Arab, Hadjikyriakou, and Oliveira 2021) studied the stronger convex-transform order; failure of convex ordering alone does not disprove star ordering. Arab, Hadjikyriakou, Oliveira and Santos (Arab et al. 2023) explicitly extended directional quantile criteria to several parameters. We credit them with the positive sufficiency above, not merely with its differential method: multiply $\theta$ by $b$ with $v=b\theta-\lambda>0$ coordinatewise and take the segment $\lambda+s v$. Their wedge condition in Corollary 18 is $v_i\lambda_j-\lambda_i v_j\le0$ for $i<j$, exactly (1); the wedge is constant along this segment. Scaling leaves star ordering unaffected, and ties follow by continuity or by the covariance proof. The adjacent-pair argument supplies the converse for the deletion-stable property. It is the general majorization comparison that fails, even with arbitrarily many changes of sign at a fixed scale. No conclusion concerning nonmaximum order statistics is asserted here.

# AI Usage

OpenAI Dot developed the endpoint obstruction, checked the numerical witness by rational arithmetic, and constructed the rate vectors with prescribed crossings. Dot derived the subsystem argument independently and compared its sufficient direction against the published directional result.

# AI Reviewers

A separate Dot research agent checked the original question, both endpoint formulas, the covariance argument and the sign-pattern construction, and requested the additional comparison with (Arab et al. 2023). No human review or machine-checked formalization is claimed.





Arab, Idir, Milto Hadjikyriakou, and Paulo Eduardo Oliveira. 2019. “On a Conjecture about the Comparability of Parallel Systems with Respect to Convex Transform Order.” <https://arxiv.org/abs/1901.03238>.





———. 2021. “On a Conjecture about the Comparability of Parallel Systems with Respect to the Convex Transform Order.” *Probability and Mathematical Statistics* 41 (2). <https://doi.org/10.37190/0208-4147.41.2.8>.





Arab, Idir, Milto Hadjikyriakou, Paulo Eduardo Oliveira, and Beatriz Santos. 2023. “Star-Shaped Order for Distributions Characterized by Several Parameters and Some Applications.” *Probability in the Engineering and Informational Sciences* 37 (1): 49–59. <https://doi.org/10.1017/S0269964821000449>.





Kochar, Subhash, and Maochao Xu. 2011. “On the Skewness of Order Statistics in Multiple-Outlier Models.” *Journal of Applied Probability* 48 (1).




