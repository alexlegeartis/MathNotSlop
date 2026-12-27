Let $u,v$ be nonconstant solutions of $\operatorname{div}(A\nabla w)=0$ in a connected open set $\Omega\subset\mathbb R^n$, $n\ge2$. The symmetric matrix $A$ is uniformly elliptic and Lipschitz on all of $\mathbb R^n$. Let $S\subset\Omega$ be a connected smooth hypersurface and $\Sigma$ a proper relatively open subset of $S$.

> “Suppose $u=0$ on $S$ and $v=0$ on $\Sigma$. Is it true that $v=0$ on all of $S$?”
>
> [Giovanni Alessandrini, Problem 3.1, p. 593](https://rendiconti.dmi.units.it/volumi/52/031.pdf#page=3), with equations (2)–(4) on pp. 592–593.

**The answer is no.** A counterexample exists in the plane with both gradients nonzero throughout $\Omega$ and $A-I$ smooth, compactly supported and arbitrarily small in any prescribed finite $C^k$ norm.

# Prescribing the trace

On $\Omega=(-1,1)^2$, take $\varepsilon>0$ and set

$$
u=y,\qquad v=(x+2)y+2\varepsilon g(x),\qquad
g(x)=\begin{cases}e^{-1/x},&x>0,\\0,&x\le0.\end{cases}
$$

On $x>0$ each derivative of $g$ is a polynomial in $1/x$ times $e^{-1/x}$, hence tends to zero as $x\downarrow0$. Thus $g$ is smooth.

The mixed derivative $v_{xy}=1$ lets us cancel $v_{xx}=2\varepsilon g''$ by choosing $A_{12}=-\varepsilon g''$ and $A_{11}=1$. We choose $A_{22}$ to make the second column divergence free. To extend this choice globally, take a smooth compactly supported cutoff $\chi$ equal to one on $[-1,1]^2$ and put

$$
B(x,y)=\chi(x,y)\begin{pmatrix}0&-g''(x)\\-g''(x)&y g'''(x)\end{pmatrix},
\qquad A=I+\varepsilon B.
$$

In $\Omega$ the first column has zero divergence, and the second has divergence $-\varepsilon g'''+\varepsilon g'''=0$. Hence for any smooth $w$,

$$
\operatorname{div}(A\nabla w)=A_{11}w_{xx}+2A_{12}w_{xy}+A_{22}w_{yy}.
$$

For $u$ every term is zero. For $v$ the first two terms cancel and $v_{yy}=0$. Both gradients are nonzero since $u_y=1$ and $v_y=x+2>1$.

The full zero set of $u$ in $\Omega$ is the connected smooth segment $S=(-1,1)\times\{0\}$. Its nonempty proper subset $\Sigma=S\cap\{x<0\}$ is relatively open. The trace $v(x,0)=2\varepsilon g(x)$ vanishes on $\Sigma$ but is positive at $(1/2,0)$.

# Global bounds

Since $B$ is smooth with compact support, all its derivatives are bounded. In particular $A$ is globally Lipschitz, as required by (4). For any fixed $k$, choose $\varepsilon>0$ so that $A-I$ is as small as desired in $C^k$ and each entry of $A-I$ has absolute value at most $1/4$. Then

$$
|\xi^\top(A-I)\xi|\le \tfrac14(|\xi_1|+|\xi_2|)^2\le \tfrac12|\xi|^2,
$$

so (3) holds with $K=2$. Neither solution vanishes on an ambient open set.

For $n>2$ use the product box $(-1,1)^n$, append an identity block to $A$, and keep both functions independent of the new coordinates. Take products of $S$ and $\Sigma$ with $(-1,1)^{n-2}$. All hypotheses persist.

# Related Work

[Alessandrini, §3](https://rendiconti.dmi.units.it/volumi/52/031.pdf#page=2) credits his 2000 paper with Favaron for the question. His Laplacian example joins two rays at a corner. Here the surface is straight and $A$ varies. [Terracini, Tortone and Vita, Theorem 1.1](https://arxiv.org/pdf/2404.06980v3#page=4) estimate $v/u$ assuming $\{u=0\}\subseteq\{v=0\}$. Agreement on a patch does not imply this inclusion.

# Lean verification

Lean 4.33.1 checks the [planar counterexample](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L293) and the [finite-order strengthening](https://github.com/alexlegeartis/MathNotSlop/blob/f1ef8d54189187eccc7b8a5087e904104e286765/results/analysis/alessandrini-level-surface-continuation-refutation/lean/Alessandrini.lean#L279), including both equations and the global bounds. The [reproduction instructions](lean/README.md) list the declarations for each hypothesis and the axioms reported by Lean. The product extension for $n>2$ is proved here only on paper.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the construction. OpenAI Codex simplified the cutoff argument and wrote the Lean proof.

# AI Reviewers {#ai-reviewers .unnumbered}

A separate OpenAI Dot review covered the original argument and source. No human peer review is claimed.

# Source and citation

[Alessandrini, p. 593](https://rendiconti.dmi.units.it/volumi/52/031.pdf#page=3) offered three Havana cigars. Current availability is unknown. This note belongs to the [SLOP collection](https://mathnotslop.github.io/overview/).

# References

Alessandrini, Giovanni. 2020. [A small collection of open problems](https://doi.org/10.13137/2464-8728/30921). *Rendiconti dell’Istituto di Matematica dell’Università di Trieste* 52, 591–600.

Alessandrini, Giovanni, and Alberto Favaron. 2000. [Sharp stability estimates of harmonic continuation along lines](https://doi.org/10.1002/1099-1476%28200008%2923%3A12%3C1037%3A%3AAID-MMA150%3E3.0.CO%3B2-B). *Mathematical Methods in the Applied Sciences* 23 (12), 1037–1056.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. [SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale](https://mathnotslop.github.io/overview/).

Terracini, Susanna, Giorgio Tortone, and Stefano Vita. 2025. [A priori regularity estimates for equations degenerating on nodal sets](https://arxiv.org/abs/2404.06980v3). arXiv:2404.06980v3.
