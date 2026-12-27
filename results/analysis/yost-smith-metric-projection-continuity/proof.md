::: slopquestion
Is every proximity map on Smith's strictly convex reflexive space continuous?
:::

Work in the real Hilbert space $H=\mathbb R\oplus\ell^2$. Smith's norm [@s78] is $$N(a,z)^2=\max(a^2,\|z\|_2^2)+a^2+\|Dz\|_2^2,$$ where $D$ is a bounded strictly positive diagonal operator with diagonal entries tending to zero. This is equivalent to the Hilbert norm and strictly convex: the last two terms form a strictly convex quadratic, while the maximum term is convex. Hence every closed linear subspace $M$ has a unique nearest-point map $P_M$ (by reflexivity and weak lower semicontinuity). Put $Q(a,z)=(2a,D^2z)$, $W=\{r:Qr\in M^\perp\}$, and $S=\{(a,z):\|z\|_2<|a|\}$, where perpendicularity is Hilbert-space perpendicularity.

::: theorem
**Theorem 1**. *$P_M$ is continuous everywhere if and only if $W\cap S=\varnothing$ or $H=M\oplus W$. If $H\ne M+W$, its discontinuity set is exactly $M+(W\cap S)$.*
:::

Write $r(x)=x-P_M(x)$, the minimizer on $x+M$. The quadratic $q(r)^2=\langle Qr,r\rangle$ is bounded above by $N(r)^2$, with equality on the closed slack cone $\|z\|_2\le |a|$. Its minimizer on $x+M$ exists exactly when $x\in M+W$, by first variation, and is unique because $Q$ is positive definite. In particular $M\cap W=\{0\}$. If $r(x)\in S$, local first variation of $N^2=q^2$ gives $r(x)\in W$. Conversely a point of $(x+M)\cap W\cap S$ minimizes $N$ since it minimizes $q$ and satisfies equality. Thus the points with slack residuals are exactly $M+(W\cap S)$. For $x_n\to x$, the residuals $r_n=(a_n,z_n)$ are bounded and their $N$-norms converge to $N(r(x))$, because distance to $M$ is Lipschitz. Every weak cluster point is feasible and minimizes $N$, so uniqueness gives $r_n\rightharpoonup r=(a,z)$. Compactness of $D$ gives $Dz_n\to Dz$ strongly, and $a_n\to a$. Therefore $$\max(a_n^2,\|z_n\|_2^2)\longrightarrow\max(a^2,\|z\|_2^2).$$ When $r\notin S$, the right side is $\|z\|_2^2$, hence weak convergence plus the upper bound on the norms forces strong convergence. All nonslack residual points are continuous. If $H=M+W$, the two closed subspaces form a direct sum with bounded coordinate maps by the bounded inverse theorem. Near a point having slack residual, the $W$-coordinate stays in $S$ and equals the nearest-point residual, so continuity holds there too. If $W\cap S$ is empty, the preceding nonslack argument already covers all points. Finally, if $H\ne M+W$ and $x\in M+(W\cap S)$, choose $u\notin M+W$ and put $x_n=x+u/n$. Their residuals cannot be slack (otherwise $x_n\in M+W$), and cannot converge strongly to the slack residual of $x$. This completes the classification.

# An explicit counterexample

For a nonzero $b\in\ell^2$ let $M=\{(0,z):\langle z,b\rangle=0\}$. This has codimension two; $(1,0)\in W\cap S$. The condition $H=M+W$ is equivalent to $b\in\operatorname{Ran}D^2$: a weighted residual for $\langle z,b\rangle=1$ must solve $D^2w=cb$ with $\langle w,b\rangle=1$, and $c=\|Dw\|_2^2>0$. Conversely if $D^2v=b$, then $\langle v,b\rangle=\|Dv\|_2^2>0$ and suitable multiples of $v$ give all required residuals. Choose indices $i_j$ with $d_{i_j}\le2^{-2j}$ and $b=\sum_{j\ge1}2^{-j}e_{i_j}$. Then $b\in\ell^2$ but $b\notin\operatorname{Ran}D^2$, since the requisite coordinates would be at least $2^{3j}$. Hence the projection is discontinuous at $(1,0)$. Explicitly $x_n=(1,e_{i_1}/n)$ has nonslack residual and therefore $\|P_M(x_n)\|_2\ge1-1/n$, whereas $P_M(1,0)=0$. Codimension two is minimal by the hyperplane projection formula (Yost's Proposition 2). Brown already constructed discontinuous metric projections in a different strictly convex reflexive renorming [@b74]; the result here is the classification for the specific Smith norm, not the first general example.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the quadratic slack-cone criterion and the range obstruction. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact Smith norm, weak-to-strong argument, direct-sum criterion and codimension-two witness.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
