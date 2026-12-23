# The conjecture

Write $S_\beta(\mu)=\iint |x-y|^\beta\,d\mu(x)\,d\mu(y)$, with Euclidean distance. For a common translation and dilation the marginals change together and $S_\beta$ scales by a positive constant, so we use uniform $[-1,1]$ marginals. The circular bivariate $L_p$ copula $\mu_p$, $p>1$, has density (Bernard, Müller, and Oesting 2024, Theorem 7) $$f_p(x,y)=c_p(1-|x|^p-|y|^p)^{-1/p},\quad |x|^p+|y|^p<1,$$ zero outside, with $c_p=[4\Gamma(1-1/p)\Gamma(1+1/p)]^{-1}$. This is the signed circular law, not its positive-quadrant image under coordinatewise absolute value. The original paper (Bernard, Müller, and Oesting 2024, Conjecture 9) proposes:

> *The solution to (6) is obtained for the circular bivariate $L_p$-norm spherical copula with $p=3-\beta$ for arbitrary $\beta\in(0,2)$.*

Here (6) denotes maximization of $S_\beta$ over all bivariate copulas.



**Theorem 1**. *The proposed copula maximizes $S_\beta$ if and only if $\beta=1$. In every other case, for any $0<y_0<1$ and any open disk about $(0,y_0)$ inside the support, some copulas of strictly larger energy agree with the proposed law off that disk and are arbitrarily close to it in total variation.*



# A necessary local regularity condition

For any compactly supported planar probability $\mu$, let $$U(x)=\int |x-y|^\beta\,d\mu(y).$$ Suppose $\mu$ dominates $c\,dx$ in a disk $B$, for $c>0$. If $\phi\in C^\infty_c(B)$ is real, $h=\partial_1\partial_2\phi$ integrates to zero on every horizontal and vertical line. Thus $\mu_t=\mu+t h\,dx$ has the same two marginals and is nonnegative for sufficiently small $|t|$. Its energy is exactly $$S_\beta(\mu_t)=S_\beta(\mu)+2t\int Uh\,dx+
 t^2\iint |x-y|^\beta h(x)h(y)\,dx\,dy.$$ At a maximum $\partial_1\partial_2U$ therefore vanishes on $B$ as a distribution. If it does not, one choice of $\phi$ gives a strict improvement for all sufficiently small $t$ of one sign.



**Lemma 2**. *If $\partial_1\partial_2U=0$ on $B$, the distribution $\partial_1\partial_2\mu$ is smooth there.*





*Proof.* Distributionally $\Delta|x|^\beta=\beta^2|x|^{\beta-2}$ in $\mathbb R^2$: integration by parts outside the radius-$r$ disk gives boundary terms of orders $r^\beta$ and $r^{\beta+1}$. Thus $g=|\cdot|^{\beta-2}*\mu$ is locally integrable and $W=\partial_1\partial_2g=\beta^{-2}\Delta\partial_1\partial_2U=0$ on $B$. At infinity $g(y)=O(|y|^{\beta-2})$. For $L=(-\Delta)^{\beta/2}$ the Riesz potential identity (Kwaśnicki 2017) gives $$Lg=k_\beta\mu,\qquad LW=k_\beta\partial_1\partial_2\mu,\qquad k_\beta>0.$$ Indeed the Fourier transform of the planar kernel is $k_\beta|\xi|^{-\beta}$, locally integrable for $\beta<2$; multiplication by $|\xi|^\beta$ recovers $\widehat\mu$, and differentiation commutes with the multiplier.

We give the local smoothing step to account for the boundary singularities that $g$ may inherit. For $V\Subset B$ choose a smooth cutoff $\chi$ compactly supported in $B$ and equal to one near $\overline V$. On tests supported in $V$ the pairing with $W$ annihilates $\chi L\phi$. The off-support kernel of $L$ gives $$LW(x)=-a_\beta\!\int g(y)\,\partial_{y_1}\partial_{y_2}
 \left[(1-\chi(y))\,|x-y|^{-2-\beta}\right]dy,\qquad x\in V.$$ This identity follows by integration by parts in $y$ against test functions; the cutoff removes the diagonal. After any $j$ derivatives in $x$ the integrand at infinity is $O(|y|^{-6-j})$. Compact parts are dominated by a constant times $|g|$, which is locally integrable. The same bounds justify cutting off at infinity, differentiating, and passing to the limit. Hence $LW$, and therefore $\partial_1\partial_2\mu$, is smooth on $V$. ◻



# The cusp

In a small disk about $(0,y_0)$ inside the $L_p$ ball one has $y>0$ and $f_p$ is bounded below. Its mixed derivative is continuous and equals $$c_p(p+1)y^{p-1}\operatorname{sgn}(x)|x|^{p-1}
 (1-|x|^p-y^p)^{-2-1/p}.$$ Along $y=y_0$ it is $A\operatorname{sgn}(x)|x|^{p-1}(1+O(|x|^p))$ for $A>0$. For $1<p<2$ it is not differentiable at zero. For $2<p<3$ its first derivative at zero vanishes but the function has no second-order Taylor expansion there. Neither continuous function can represent a smooth distribution. The lemma now gives the claimed strict improvement for every $\beta\ne1$, since $p=3-\beta\in(1,3)$. For $\beta=1$ the maximizer $\mu_2$ is the known result of Bernard and Müller (Bernard and Müller 2020).

# Related Work and Scope

The spherical density and its proposed role come from (Bernard, Müller, and Oesting 2024); the ordinary Gini mean-difference case is due to (Bernard and Müller 2020). Fractional inversion is classical (Kwaśnicki 2017). The obstruction rules out the conjectured optimizer but does not identify the actual maximizing copula when $\beta\ne1$. The endpoints $0$ and $2$ are not part of the conjecture. The independent Lean contribution (Left to Solve contributors 2026) for the same source concerns its Theorem 8, on a gamma quotient and correlations, not its Conjecture 9.

# AI Usage

OpenAI Dot developed the marginal-preserving variation and the mixed-derivative test, checked the original density and conjecture against the authors’ paper, and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review checked feasibility of both signs of the perturbation, distributional Riesz inversion, the cutoff and integrable tails, and the loss of differentiability at the coordinate axis. No human review or machine formalization of this proof is claimed.





Bernard, Carole, and Alfred Müller. 2020. “Dependence Uncertainty Bounds for the Energy Score and the Multivariate Gini Mean Difference.” *Dependence Modeling* 8: 239–53. <https://doi.org/10.1515/demo-2020-0014>.





Bernard, Carole, Alfred Müller, and Marco Oesting. 2024. “$L_p$-Norm Spherical Copulas.” *Journal of Multivariate Analysis* 201: 105262. <https://doi.org/10.1016/j.jmva.2023.105262>.





Kwaśnicki, Mateusz. 2017. “Ten Equivalent Definitions of the Fractional Laplace Operator.” *Fractional Calculus and Applied Analysis* 20: 7–51. <https://doi.org/10.1515/fca-2017-0002>.





Left to Solve contributors. 2026. “Formalization of the Correlation Gamma Quotient in Bernard–Müller–Oesting, Theorem 8.” <https://github.com/lefttosolve2/open-math-agents/pull/129136>.




