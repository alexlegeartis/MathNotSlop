# Original question and criterion

Bhamidi, van der Hofstad and Sen (Bhamidi, Hofstad, and Sen 2018) construct limiting metric-measure spaces $M_i^{\mathbf c}(\lambda)$ for $\mathbf c\in\ell^3_\downarrow\setminus\ell^2_\downarrow$ and $\lambda\in\mathbb R$. Problem 8.1 asks: *Find necessary and sufficient conditions on $\mathbf c$ that ensure compactness of the spaces $M_i^{\mathbf c}(\lambda)$ for $i\ge1$.*



**Theorem 1**. *Set $$F_{\mathbf c}(u)=\sum_{j\ge1}c_j^2(1-e^{-u c_j}).$$ For each fixed $\lambda\in\mathbb R$, almost surely every $M_i^{\mathbf c}(\lambda)$ is compact if $$\int_1^\infty\frac{du}{u F_{\mathbf c}(u)}<\infty .$$ If the integral diverges, almost surely every $M_i^{\mathbf c}(\lambda)$ is unbounded.*



# Jump weights in an excursion

In the Bhamidi–van der Hofstad–Sen construction the jump of size $c_j$ occurs at $\xi_j\sim\operatorname{Exp}(c_j)$, independently over $j$. Excursion intervals are those of the compensated jump process with linear drift $\lambda$ reflected at its past minimum. We will not condition the jump times on the excursion.

Fix a deterministic bounded rational-endpoint interval $I=(a,b]$ and let $p_j=e^{-a c_j}-e^{-b c_j}$. Then $p_j\le |I|c_j$ and $|p_j-|I|c_j|\le C_I c_j^2$. The centered independent series $$\sum_j c_j\bigl(\mathbf 1_{\{\xi_j\in I\}}-p_j\bigr)$$ converges almost surely: its total variance is at most $|I|\sum_j c_j^3<\infty$. The multipliers $w_j(u)=1-e^{-u c_j}$ are decreasing in $j$, because the entrance weights are decreasing, and lie in $[0,1]$. By summation by parts, the weighted tail from $N$ onward is bounded uniformly in $u$ by the supremum of the absolute unweighted partial sums starting at $N$. This tends to zero almost surely. The deterministic bias is absolutely bounded by $C_I\sum_j c_j^3$. Hence $$\sum_{\xi_j\in I}c_j(1-e^{-u c_j})
       =|I|F_{\mathbf c}(u)+O_{I,\omega}(1).$$ For finite $u$ the positive sums are finite almost surely, also by their expectation bound $|I|u\sum_j c_j^3$. Also $F_{\mathbf c}(u)\to\infty$ by monotone convergence and $\mathbf c\notin\ell^2$. Intersect these events over rational intervals. An arbitrary bounded interval with positive length, including a random excursion and any endpoint convention, is squeezed between rational intervals with lengths arbitrarily close to its own. We obtain, on a single event and simultaneously for all such $I$, $$
 \sum_{\xi_j\in I}c_j(1-e^{-u c_j})
          \sim |I|F_{\mathbf c}(u).$$

# From excursion weights to the metric graph

Let $I$ be one of the bounded positive-length excursions in (Bhamidi, Hofstad, and Sen 2018, sec. 2.3.2). Put $\zeta=|I|$ and $C^2=\sum_{\xi_j\in I}c_j^2$. Finiteness of $C$ holds simultaneously on bounded intervals, since $\mathbb E\sum_{\xi_j\le t}c_j^2\le t\sum_jc_j^3$; positivity and $\sum_{\xi_j\in I}c_j=\infty$ follow from the interval asymptotic. The coordinates of the inhomogeneous continuum random tree used in the component are $\theta_j=c_j/C$ for its jumps. By the interval asymptotic, $$\sum_{\xi_j\in I}\theta_j(1-e^{-u\theta_j})
       \sim \frac{\zeta}{C}F_{\mathbf c}(u/C).$$ Blanc-Renaudie’s compactness theorem (Blanc-Renaudie 2023, Theorem 3.3 and Lemmas 6.5–6.6) says that this tree is compact if the integral of $1/[u\sum_j\theta_j(1-e^{-u\theta_j})]$ at infinity is finite, and unbounded otherwise. The last display and $v=u/C$ give exactly the criterion in the theorem.

In the Bhamidi–van der Hofstad–Sen construction the tree law is tilted by a probability density, preserving these almost sure conclusions conditional on the parameters. Next a finite Poisson number of pairs of points are identified. The quotient map preserves compactness when the tree is compact. It also preserves unboundedness when the tree is unbounded: with $A$ the finite set of identified endpoints and $o$ a fixed point, the quotient distance from $o$ to $x$ is at least the original distance $d(x,A\cup\{o\})$. Indeed a route has either no identification or a last identification endpoint. A finite set in an unbounded space has unbounded distances to some points. Finally the component metric is multiplied by $\zeta/C>0$, which changes neither conclusion. The almost sure conclusion holds for the countable collection of components at the fixed $\lambda$.

#### A logarithmic threshold.

If $c_j\sim j^{-1/2}(\log j)^{a/2}$ with $a\ge0$, then $F_{\mathbf c}(u)\asymp(\log u)^{a+1}$. For the lower bound, use $j\le u$, where $1-e^{-u c_j}$ is bounded away from zero for large $u$. For the upper bound sum $c_j^2$ up to $u^3$; beyond $u^3$, bound by the sum of $u c_j^3$, which is $O(u^{-1/2}(\log u)^{3a/2})$. Thus every component is compact for $a>0$, and all are unbounded at $a=0$.

# Related Work

Blanc-Renaudie settled the earlier deterministic tree question of Aldous, Miermont and Pitman. The extra step here is to recover that tree’s criterion from the original deterministic entrance weights, even though an excursion depends on the jump times.

Broutin, Duquesne and Wang (Broutin, Duquesne, and Wang 2022) constructed compact graphs via the Grey condition for a Lévy height process. In the pure-jump entrance regime their branching mechanism is, up to the constant rate convention, $$\psi(u)=\alpha u+\kappa\sum_jc_j(e^{-u c_j}-1+u c_j)
        =\alpha u+\kappa\int_0^u F_{\mathbf c}(v)\,dv
 \quad(\kappa>0).$$ As $F_{\mathbf c}$ is increasing, concave and zero at zero, the integral is between $uF_{\mathbf c}(u)/2$ and $uF_{\mathbf c}(u)$. The Grey condition is thus exactly the criterion above at infinity. Our necessity is for the metric spaces already defined by (Bhamidi, Hofstad, and Sen 2018), not a claim that the continuous height coding exists outside its hypothesis. We do not address Problem 8.2 or convergence in a stronger metric topology.

# AI Usage

OpenAI Dot developed the almost sure jump-weight comparison for random excursion intervals, combined it with the deterministic tree compactness theorem, and checked the unbounded quotient and borderline example.

# AI Reviewers

An independent OpenAI agent verified the original Problem 8.1 and component parameter formula, the rational-interval reduction, the cited tree theorem’s unbounded case, and the effect of tilting and finitely many identifications.





Bhamidi, Shankar, Remco van der Hofstad, and Sanchayan Sen. 2018. “The Multiplicative Coalescent, Inhomogeneous Continuum Random Trees, and New Universality Classes for Critical Random Graphs.” *Probability Theory and Related Fields* 170: 387–474. <https://doi.org/10.1007/s00440-017-0760-6>.





Blanc-Renaudie, Arthur. 2023. “Compactness and Fractal Dimensions of Inhomogeneous Continuum Random Trees.” *Probability Theory and Related Fields* 185: 961–91. <https://doi.org/10.1007/s00440-022-01138-9>.





Broutin, Nicolas, Thomas Duquesne, and Minmin Wang. 2022. “Limits of Multiplicative Inhomogeneous Random Graphs and Lévy Trees: The Continuum Graphs.” *The Annals of Applied Probability*. <https://arxiv.org/abs/1804.05871>.




