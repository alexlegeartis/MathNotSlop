## Question

Conjecture 5.2 of Rus (Rus 2016), p. 168, concerns a real Banach space $X$ and a self-map $f$. Its hypotheses are $$f\in C^1(X,X),\qquad
\rho(D(f^k)(x))<1\ (x\in X,\ k\ge1),\qquad
f(x_*)=x_*.$$

> Then $f$ is a Picard operator.

Here Picard means a unique fixed point and convergence of every orbit to that point. Later versions (Rus 2018; Berinde, Măruşter, and Rus 2019) allow convex open invariant domains. We answer the original conjecture negatively, even when all the radii vanish.

## Counterexample

::: theorem
**Theorem 1**. *On the real Hilbert space $H=\ell^2(\mathbb N)$ there is a continuous homogeneous quadratic polynomial with a unique fixed point, all iterate derivatives compact and quasinilpotent, and a nonconvergent orbit.*
:::

::: proof
*Proof.* For $x=(x_j)_{j\ge1}$ set $F(x)=(0,x_1^2,x_2^2,\ldots)$. Coordinatewise multiplication is a continuous bilinear map from $H\times H$ to $H$, since $\|xy\|_2\le\|x\|_2\|y\|_2$. Thus $F$ is a smooth polynomial. Its fixed-point equation forces all coordinates to be zero recursively.

For $k\ge1$, $F^k(x)$ has $k$ initial zeros followed by $x_j^{2^k}$. Hence its derivative is the $k$-step unilateral shift with weights $2^k x_j^{2^k-1}$. The weights tend to zero, so finite-rank truncations converge to the derivative in operator norm. The derivative is compact. No nonzero eigenvalue is possible: the first $k$ coordinates of an eigenvector with nonzero eigenvalue must vanish, and induction over coordinate blocks forces the eigenvector to vanish. The compact-operator spectral theorem, applied to the complexification, gives spectrum $\{0\}$. Consequently $\rho(D(F^k)(x))=0$ for every $x,k$.

On the other hand, for the standard unit vectors $e_j$, $F^n(e_1)=e_{n+1}$ never approaches zero. For $a>1$ the orbit of $ae_1$ is even unbounded. ◻
:::

## Bounded open invariant domain

Let $\phi(t)=2t^2/(1+t^2)$ and define $G(x)=(0,\phi(x_1),\phi(x_2),\ldots)$ over the real space $H$. Since $|\phi(t)|\le|t|$, every centered open ball is invariant, including the radius-two ball. Moreover, $\phi(0)=\phi'(0)=0$ and $\phi(1)=1$. The coordinatewise map is $C^1$: Taylor's remainder on a bounded scalar interval obeys $\|r\|_2\le C\|h\|_\infty\|h\|_2\le C\|h\|_2^2$, and the diagonal derivative varies continuously in operator norm. The derivative of $G^k$ is again a $k$-step shift with weights $(\phi^{\circ k})'(x_j)\to0$. The same compactness and spectral argument applies. The unique fixed point is zero, but $G^n(e_1)=e_{n+1}$.

## Related work and scope

Rus's 2016 article discusses the finite-dimensional Belitskii--Lyubich conjecture and Shih--Wu's counterexample to the condition on the first derivative alone. That example has a second iterate derivative of spectral radius four and does not meet the hypotheses here. The present counterexample also meets the later open-domain formulation of the all-iterate conjecture. The nonlinear operator itself is not compact on a ball, and we do not address the separate compact-map Conjecture 5.1 or the finite-dimensional question. The weighted-shift spectral argument is classical.

## AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the nonlinear shift counterexamples and checked the original and later problem statements, the compactness of all iterate derivatives and the failure of norm convergence. Targeted literature and solved-problem searches found no exact earlier counterexample; this is not an exhaustive priority claim.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer independently checked both constructions and their exact hypotheses. No proof-assistant verification or human peer review is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-bmr2019 .csl-entry}
Berinde, Vasile, Ştefan Măruşter, and Ioan A. Rus. 2019. "On an Open Problem Regarding the Spectral Radius of the Derivatives of a Function and of Its Iterates." *Creative Mathematics and Informatics* 28 (1): 33--39.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::

::: {#ref-rus2016 .csl-entry}
Rus, Ioan A. 2016. "Remarks on a LaSalle Conjecture on Global Asymptotic Stability." *Fixed Point Theory* 17 (1): 159--72. <https://www.math.ubbcluj.ro/~nodeacj/download.php?f=161-rus-final.pdf>.
:::

::: {#ref-rus2018 .csl-entry}
---------. 2018. "Some Problems in the Fixed Point Theory." *Advances in the Theory of Nonlinear Analysis and Its Applications* 2: 1--10. <https://dergipark.org.tr/en/download/article-file/596098>.
:::
:::
