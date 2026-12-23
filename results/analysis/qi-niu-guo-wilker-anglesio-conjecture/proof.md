# Original question

Qi and Niu (Qi and Niu 2008) (2008, Eq. 8.7), and the final joint article with Guo (Qi, Niu, and Guo 2009) (2009, Eq. 8.10), propose for $\alpha,\beta,\lambda,\mu>0$, $\alpha\lambda=2\beta\mu$, and $0<x<\pi/2$, with $A=\sin x/x$ and $B=\tan x/x$, the inequality $$\frac{16\mu}{\pi^4}x^4B^\beta
 <\lambda A^\alpha+\mu B^\beta-(\lambda+\mu)
 <\frac{\lambda\alpha[5\lambda\alpha+\mu(12+5\alpha)]}{360\mu}x^4B^\beta.$$ Divide by $\mu B^\beta$ and write $u=-\log A$, $v=\log B$ and $c_\alpha=2(1-e^{-\alpha u})/\alpha$. The question is whether $$\label{eq:conj}
  \frac{16}{\pi^4}<\frac{H_{\alpha,\beta}(x)}{x^4}
  <\frac{\beta(10\beta+12+5\alpha)}{180},
  \qquad H_{\alpha,\beta}=1-(1+\beta c_\alpha)e^{-\beta v}$$ holds for all positive $\alpha,\beta$.



**Theorem 1**. *The lower inequality in <a href="#eq:conj" data-reference-type="eqref" data-reference="eq:conj">[eq:conj]</a> fails near $\pi/2$ for every $\alpha>0$ and $0<\beta<1$. Both inequalities hold, with the stated sharp constants, for every $\alpha\ge2$ and $\beta\ge1$.*





*Proof.* Let $y=\pi/2-x$. Since $A\to2/\pi$ and $B\sim 2/(\pi y)$, $$H_{\alpha,\beta}=1-D y^\beta+o(y^\beta),\qquad
 D=(1+\beta c_\alpha(\pi/2))(\pi/2)^\beta>0 .$$ But $16x^4/\pi^4=1-8y/\pi+O(y^2)$, so the lower bound is false if $\beta<1$. The upper bound also fails for any positive $\alpha,\beta$ for which the proposed upper constant is less than $16/\pi^4$, by this endpoint limit; for instance $\alpha=2,\beta=1/10$.

For the positive quadrant Euler products for sine and cosine give, with $z=x^2/\pi^2\in(0,1/4)$, $$u=\sum_{j\ge1}\frac{\zeta(2j)}{j}z^j,\qquad
 v=\sum_{j\ge1}(4^j-2)\frac{\zeta(2j)}{j}z^j.$$ Thus $v\ge2u$ and $v\ge x^2/3$. Also $c_\alpha=2\int_0^u e^{-\alpha s}\,ds\le 2u$ and it decreases with $\alpha$. The function $H_{\alpha,\beta}$ increases with $\alpha$, and with $\beta$ because its derivative in $\beta$ is $$e^{-\beta v}(v-c_\alpha+\beta vc_\alpha)>0 .$$ The original article records the classical sharp Wilker–Anglesio bound at $\alpha=2,\beta=1$ (Eq. 8.7 of (Qi, Niu, and Guo 2009)): $$16/\pi^4 < H_{2,1}(x)/x^4<8/45 .$$ This implies the lower bound throughout the quadrant.

For the upper bound first observe $$u\le \frac{x^2}{6(1-z)},\qquad
 -\log(1-z)\le 4z/3 < \pi^2z/6\le v/2,
 \qquad u e^{-v/2}\le x^2/6.$$ The first estimate uses $\zeta(2j)/j\le\zeta(2)$, and the second follows by integrating $(1-z)^{-1}$. For $\alpha\ge2$, $$c_2-c_\alpha=2\int_0^u(e^{-2s}-e^{-\alpha s})\,ds
 \le(\alpha-2)u^2 .$$ It follows that $$H_{\alpha,1} \le H_{2,1}+(\alpha-2)u^2e^{-v}
 < [8/45+(\alpha-2)/36]x^4.$$ For $\beta\ge1$, differentiation gives $$\partial_\beta(H_{\alpha,\beta}/\beta)
 =\frac{e^{-\beta v}(1+\beta v+\beta^2vc_\alpha)-1}{\beta^2}
 \le v(c_\alpha-v/2)e^{-\beta v}.$$ Indeed, $1-(1+a)e^{-a}=\int_0^a t e^{-t}\,dt\ge a^2e^{-a}/2$ for $a\ge0$. Since $v(c_\alpha-v/2)\le c_\alpha^2/2\le2u^2$, we obtain $$\partial_\beta(H_{\alpha,\beta}/\beta)\le x^4/18 .$$ Integrating from one proves the strict upper estimate $$H_{\alpha,\beta} < \frac{\beta(10\beta+12+5\alpha)}{180}x^4 .$$ Finally $u=x^2/6+x^4/180+O(x^6)$ and $v=x^2/3+7x^4/90+O(x^6)$ show that the upper coefficient is the limit at zero. At $\pi/2$ the limit of $H_{\alpha,\beta}/x^4$ is $16/\pi^4$. Both constants are sharp in the proved quadrant. ◻



# Scope

This refutes the original universally quantified conjecture and gives a sharp replacement on the full quadrant specified above. The exact complete validity region in the parameter plane is not claimed. The classical sharp base case and Euler products are prior. Targeted literature and Left to Solve queries for the exact conjecture did not find another resolution; this is not an absolute priority assertion.

# AI Usage

An OpenAI research agent located the original question, derived the endpoint counterexample and the sharp positive-parameter estimates. OpenAI Dot prepared this note.

# AI Reviewers

A separate coordinating OpenAI Dot pass checked the expansion, Euler-product estimates, parameter derivatives, integration and limiting constants; mathematical pass. No human or Lean verification is claimed.





Qi, Feng, and Da-Wei Niu. 2008. “Refinements, Generalizations, and Applications of Jordan’s Inequality and Related Problems.” <https://rgmia.org/papers/v11n2/refine-jordan-kober.pdf>.





Qi, Feng, Da-Wei Niu, and Bai-Ni Guo. 2009. “Refinements, Generalizations, and Applications of Jordan’s Inequality and Related Problems.” *Journal of Inequalities and Applications*, 271923. <https://doi.org/10.1155/2009/271923>.




