::: slopquestion
For every convex body in $\mathbb R^3$, does the proposed lower bound for $V_2(K)^2$ in terms of the first intrinsic volumes of its three coordinate sections hold, with equality only on origin-symmetric coordinate crosspolytopes?
:::

The proposed bound is $$V_2(K)^2\ge\frac1{16}\left(\sum_{i=1}^3 V_1(K\cap e_i^\perp)^2\right)^2
-\frac18\sum_{i=1}^3 V_1(K\cap e_i^\perp)^4.$$ Here $V_2$ is half surface area in three dimensions, and $V_1$ is half perimeter for planar convex sets.

::: theorem
**Theorem 1**. *The inequality is false, including for convex bodies with the origin strictly interior.*
:::

::: proof
*Proof.* Take $T=\operatorname{conv}(0,e_1,e_2,e_3)$. Its three coordinate faces have area $1/2$ and the remaining equilateral face area $\sqrt3/2$. Thus $V_2(T)^2=(48+24\sqrt3)/64$. Every coordinate section is a right isosceles triangle with unit legs, so its first intrinsic volume is $L=(2+\sqrt2)/2$. The proposed right side becomes $3L^4/16=(51+36\sqrt2)/64$. The difference of right and left sides is $(3+36\sqrt2-24\sqrt3)/64>0$, using $\sqrt2>7/5$ and $\sqrt3<7/4$. For a strictly interior origin, put $K=T-(e_1+e_2+e_3)/100$. Translation leaves its surface area unchanged and each coordinate section is a translated right isosceles triangle with legs $99/100$. The right side becomes $(99/100)^4(51+36\sqrt2)/64$. Bernoulli's inequality yields $(99/100)^4\ge24/25$, so 64 times the right side is strictly greater than $(24/25)(51+252/5)=97.344$, whereas 64 times the left side is less than $48+42=90$. This gives the required strict counterexample. ◻
:::

The source motivates the bound by Heron's formula and distinguishes it from known upper bounds for projections. We do not assert a replacement constant or any statement for the centrally symmetric class.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot derived the right tetrahedron example and translated interior version. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact original inequality, intrinsic-volume normalization, face areas and strict rational comparison.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
