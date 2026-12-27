::: slopquestion
If Clarke and Michel--Penot subdifferentials coincide at a point of a DC function, must the Rubinov and symmetric Mordukhovich subdifferentials coincide there?
:::

::: theorem
**Theorem 1**. *There is a finite globally DC semialgebraic $F:\mathbb R^2\to\mathbb R$ for which, at zero, $\partial_{\rm Cl}F=\partial_{\rm MP}F=Q=[-1,1]^2$, yet $\partial_{\rm R}F=\partial Q$ and $\partial_{\rm M}^{0}F=\partial Q\cup[0,(1,-1)]$. Here $\partial_{\rm M}^{0}$ is the union of lower and upper limiting subdifferentials.*
:::

Set $u=x-y,\ v=x+y,\ q=(v_+)^2,\ a=(1,-1)$, and let $$F(x,y)=|x|-|y|+(u-q)_+-(u+q)_+.$$ It is DC, with convex components $G=|x|+\max(u,q)$ and $H=|y|+q+\max(u+q,0)$, since $q$ is convex and $(u-q)_+=\max(u,q)-q$.

# Directed, Michel--Penot and Clarke subdifferentials

Since $q$ is differentiable at zero with zero gradient, $$\partial G(0)=[-1,1]e_1+[0,a],\qquad
 \partial H(0)=[-1,1]e_2+[0,a].$$ The directed convex-set embedding is Minkowski additive, so the common segment cancels. The directed subdifferential is thus the same as for $f_0(x,y)=|x|-|y|$, whose Rubinov visualization is exactly $\partial Q$ (the original Example 4.6 in [@bf]). Explicitly, the positive and negative geometric-difference parts are empty because the directional derivative is even and takes both signs. Directions with both coordinates nonzero give the vertices $(\operatorname{sgn}l_1,-\operatorname{sgn}l_2)$; coordinate directions give the four full edges by the one-dimensional directed interval visualization.

The perturbation is bounded in absolute value by $2q=O(\|(x,y)\|^2)$. The Michel--Penot derivative is therefore $$\sup_b\limsup_{t\downarrow0}\frac{F(t(b+d))-F(tb)}t
 =\sup_b(f_0(b+d)-f_0(b))=|d_1|+|d_2|.$$ Coordinatewise triangle inequalities give the upper bound, attained by choosing each $b_i$ independently on a suitable ray. Hence $\partial_{\rm MP}F(0)=Q$.

For small positive $v$, the strip $|u|\le q=v^2<v$ lies in the positive quadrant. Outside it, the differentiable gradients differ from those of $f_0$ by quantities tending to zero. Inside its open interior the function is $-q$, with gradient tending to zero. Where $v\le0$ the perturbation vanishes. All essential limiting gradients lie in $Q$; its four vertices arise along fixed rays in the four quadrants with $u\ne0$, eventually outside the strip. Taking their convex hull proves $\partial_{\rm Cl}F(0)=Q$.

# Limiting subdifferentials

Along $(x,y)=(t,t)$ for small positive $t$, $F$ is smoothly quadratic in a neighborhood, with gradient $-4t(1,1)\to0$. These are proximal subgradients, and $0\in\partial_{\rm M}F(0)\setminus\partial Q$. This already refutes the conjecture.

For the exact symmetric set, outside the strip the coordinate axes give the ordinary horizontal or vertical regular sub- or superdifferential intervals of $f_0$ plus the gradient of a smooth correction tending to zero. Other points there have limiting vertex gradients. Inside the strip the smooth gradient tends to zero. At its lower seam $u=-q$, locally $F=\min(u,-q)$, so the regular superdifferential is $[a,-\nabla q]$ and the subdifferential is empty. At the upper seam $u=q$, $F=\max(-q,u-2q)$, so the regular subdifferential is $[-\nabla q,a-2\nabla q]$ and the superdifferential is empty. These regular intervals are also proximal: the component functions are smooth with bounded local Hessian, and convex combinations of their supporting first-order bounds give the stated intervals. At zero the two regular sets are empty because the even directional derivative takes both signs. This exhausts the nonsmooth loci in a punctured neighborhood. Taking outer limits shows that the symmetric limiting set is contained in $\partial Q\cup[0,a]$. Every boundary edge occurs along a coordinate axis, and the full interval $[0,a]$ occurs as the limit of upper-seam intervals with $v\downarrow0$. Equality follows.

# Related work and scope {#related-work-and-scope .unnumbered}

Baier, Farkhi and Roshchina [@bfr Theorem 3.17] establish equality with the symmetric Mordukhovich subdifferential of the *directional derivative*, rather than that of the original function. Their Example 4.3 illustrates this distinction but does not satisfy the equality premise of Conjecture 4.8. Our counterexample does. The adjacent Treiman question is not addressed.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the planar DC cusp construction, evaluated the subdifferentials and drafted the proof. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the source conjecture, directed interval cancellation, essential gradients, and limiting seam calculation.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
