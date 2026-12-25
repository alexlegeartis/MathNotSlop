# A locally uniformly rotund body with nonrotund closed difference body (1996)

## The historical question

Open Problem 4.6 in (Klee, Veselý, and Zanco 1996, 204) assumes a nonreflexive space admitting a $\tau$-LUR body, and asks:

> *"Does then $X$ contain two $\tau$-LUR bodies $C,D$ such that $C\mathbin{\overline{+}}D$ is not rotund?"*
>
> [Original question, 1996](https://matwbn.icm.edu.pl/ksiazki/sm/sm120/sm12031.pdf#page=8)

Their overlined sum denotes norm closure of $C+D$. In Definition 1.3 of that paper a linear topology means jointly continuous addition and scalar multiplication. The property at a boundary point $x$ means that $z_n\in C$ and $\mathrm{dist}((x+z_n)/2,\partial C)\to0$ imply $z_n\to_\tau x$. Distances and closures here and below use the original norm.

::: theorem
**Theorem 1**. *Let $X$ be any nonreflexive real normed space with such a $\tau$-LUR body. There is a $\tau$-LUR body $C$ for which $\overline{C-C}$ contains a nondegenerate exposed boundary segment.*
:::

## A symmetric gauge

Translate a given body to contain zero in its interior, and let $p$ be its gauge. It is positive away from zero, subadditive, positively homogeneous, bounded above and below by positive multiples of the norm, and Lipschitz. Put $$q(x)=\sqrt{p(x)^2+p(-x)^2}.$$ The Euclidean triangle inequality gives an equivalent norm. If $q(u_n)=q(u)=1$ and $q((u_n+u)/2)\to1$, then the unit two-vectors $(p(u_n),p(-u_n))$ converge to $(p(u),p(-u))$, by Euclidean midpoint equality and the coordinatewise convexity bound. The same bound forces $p((u_n+u)/2)\to p(u)>0$. Normalize $v_n=u_n/p(u_n)$, $v=u/p(u)$. By boundedness and the Lipschitz property of $p$, the normalized midpoint gauges tend to $1$. For $z$ in the original body with $p(z)>0$, $\mathrm{dist}(z,\partial C_{\rm old})\le
\|z\|(1/p(z)-1)$. Thus $v_n\to_\tau v$, and scalar continuity gives $u_n\to_\tau u$. In particular, for $x\ne0$ and bounded $z_n$, $$D_q(x,z_n)=\frac{q(x)^2+q(z_n)^2}{2}
             -q((x+z_n)/2)^2\to0
 \quad\Longrightarrow\quad z_n\to_\tau x .$$ Indeed $D_q\ge(q(x)-q(z_n))^2/4$; normalize the two vectors as above. No implication from norm convergence to $\tau$-convergence is assumed.

## The missing maximum

Choose a closed codimension-two subspace $Y$ and a topological direct sum $X=Y\oplus\mathbb Re\oplus\mathbb Rf$, using two independent bounded functionals. Since $X$ is nonreflexive, so is $Y$. There exists a nonnegative Lipschitz convex $h:Y\to\mathbb R$ strictly positive on $q(y)\le1$, but with $h(y_n)\to0$ for some sequence from that ball. If the Banach completion $\widehat Y$ is nonreflexive, James's theorem (James 1964) gives a norm-one functional $\varphi$ not attaining supremum $1$; take $h(y)=\max(1-\varphi(y),0)$ and approximate the supremum in the dense unit ball of $Y$. If $\widehat Y$ is reflexive then $Y$ is incomplete; take a missing norm-one point $u\in\widehat Y\setminus Y$ and $h(y)=q(y-u)$. Unit-ball approximation in $Y$ yields the sequence.

## Countably many curvature constraints

For $x=y+te+sf$ write $$R(x)=\max(q(y)^2,s^2),\quad M=1+q(e)+q(f),\quad
 b_j=\frac{2^{-j}}{1+h(0)},\quad \epsilon_j=b_j^2 .$$ Let $c_j=1+\epsilon_j M^2$, $F_j(x)=R(x)+b_j h(y)+\epsilon_j q(x)^2$, and $C=\{x:F_j(x)\le c_j\text{ for all }j\ge1\}$. These are continuous convex functions, uniformly Lipschitz on every bounded ball. At zero $F_j(0)\le1/2$, so $C$ has nonempty interior; the first constraint bounds $q(x)^2$, so $C$ is a body. Taking $j\to\infty$ gives $R(x)\le1$. Equality would imply $0<h(y)\le b_j M^2$ for every $j$; hence $R(x)<1$ throughout $C$. Fix $x\in\partial C$, $z_n\in C$, with midpoints $m_n$ approaching the boundary. The seminorm $\sqrt{R}$ gives $\sqrt{R(m_n)}\le(\sqrt{R(x)}+1)/2<1$ uniformly. Because $q,h$ stay bounded, the tail constraints $F_j(m_n)\le c_j$ have uniformly positive slack for $j\ge J$, for some fixed $J$. The minimum slack on $1\le j<J$ must tend to zero: otherwise uniform local Lipschitz bounds would give a fixed ball around a subsequence of midpoints contained in $C$. Choose a minimizing index $j_n$. Convexity implies $$\epsilon_{j_n}D_q(x,z_n)\le c_{j_n}-F_{j_n}(m_n)\to0.$$ Since the indices range over a fixed finite set, $D_q\to0$. The preceding gauge argument gives $z_n\to_\tau x$, establishing $\tau$-LUR.

## The exposed segment

For $|t|\le1$ and $s=\pm1$ let $p_n^s(t)=y_n+te+sf$. Here $R(p_n^s)=1$, $q(p_n^s)\le M$, and $F_j(p_n^s)\le c_j+b_1h(y_n)$. With $\lambda_n=(1+2b_1 h(y_n))^{-1}\to1$, convexity and $F_j(0)\le c_j-1/2$ give $F_j(\lambda_n p_n^s)\le c_j$. Thus the differences of $\lambda_n p_n^+(t)$ and $\lambda_n p_n^-(-t)$ lie in $C-C$ and converge to $2te+2f$. Every point of $C$ has $|s|<1$, so the supporting plane $s=2$ of $\overline{C-C}$ contains the nondegenerate segment $\{2te+2f:-1\le t\le1\}$. As $-C$ is also $\tau$-LUR, the theorem answers the question.

## Related work

The ordinary rotund extension and reflexive stability results in (Klee, Veselý, and Zanco 1996, Theorem 1.5, Corollary 4.4) are prior. Their Remark 4.5 explains why the existing extension does not preserve local uniform rotundity. The present construction uses a positive convex gap with vanishing infimum and constraints whose small curvature is active only at infinity in the index. The closed-sum distinction is essential; we do not assert that the exposed segment lies in the unclosed difference body. No absolute priority claim is made.

## AI Usage {#ai-usage .unnumbered}

An OpenAI Dot research agent developed the mathematical argument and checked the original question and related literature.

## AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot reviewer checked the mathematical proof and its scope, including gauge symmetrization, positivity of the convex gap, finite-index slack and the exposed boundary segment. No human verification or formalization is claimed.

::: {#refs .references .csl-bib-body .hanging-indent entry-spacing="0"}
::: {#ref-james .csl-entry}
James, Robert C. 1964. "[Weak compactness and reflexivity]{.nocase}." *Israel Journal of Mathematics* 2: 101--19.
:::

::: {#ref-kvz .csl-entry}
Klee, Victor, Libor Veselý, and Clemente Zanco. 1996. "[Rotundity and smoothness of convex bodies in reflexive and nonreflexive spaces]{.nocase}." *Studia Mathematica* 120 (3): 191--204. <https://doi.org/10.4064/sm-120-3-191-204>.
:::

::: {#ref-kravatskiy2026slop .csl-entry}
Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
:::
:::
