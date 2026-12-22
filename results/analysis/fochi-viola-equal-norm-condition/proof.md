# The question

Fochi and Viola (Fochi and Viola 2013), §2 and the discussion after Theorem 3, ask whether their condition (C), equivalently (C$'$), characterizes inner-product spaces among real normed spaces of dimension at least three. In their equivalent formulation, for every $x,y$ with $\|x\|<\|y\|$ one seeks $z$ such that $$\|z\|=\|2x-z\|=\|y\|,\qquad
\|y+z\|=\|y+2x-z\|,\qquad
\|y-z\|=\|y-2x+z\|.$$



**Theorem 1**. *Every real normed space of dimension at least four satisfies (C$'$). In particular, $\ell_\infty^4$ refutes the proposed characterization.*





*Proof.* It suffices to work in a four-dimensional subspace containing $x$ and $y$. First assume the norm strictly convex. Set $K=\{v:\|v\|\le\|y\|\}$. If $x=0$, the continuous odd function $z\mapsto\|y+z\|-\|y-z\|$ vanishes somewhere on the connected norm sphere $\partial K$; both required equalities then hold.

Otherwise fix an auxiliary Euclidean structure and write $e=x/|x|$, where $|\cdot|$ denotes Euclidean length. Let $D$ be the orthogonal projection of $K$ to $e^\perp$. For $w\in D$, write its fiber as $w+[\ell(w),r(w)]e$. The lower endpoint is convex and the upper endpoint concave on $D$, hence continuous on its interior. On $\partial D$ each fiber is a singleton: a supporting hyperplane of $D$ lifts to a supporting hyperplane of $K$, and strict convexity precludes a segment in that hyperplane. Compactness of $K$ moreover gives continuity at these boundary points, since every convergent subsequence of either endpoint must give the same unique limit.

The width $b=r-\ell$ is continuous, even and concave. It vanishes on $\partial D$, while $b(0)=2\|y\|/\|e\|>2|x|$. Thus $E=\{w\in D:b(w)\ge 2|x|\}$ is a centrally symmetric compact convex body with $0$ in its interior, lying in $\operatorname{int}D$. Its boundary is antipodally homeomorphic to $S^2$ by radial projection, and every $w\in\partial E$ satisfies $b(w)=2|x|$. For $z(w)=w+r(w)e$, both $z(w)$ and $2x-z(w)=z(-w)$ lie on $\partial K$: the second identity uses $r(-w)=-\ell(w)$ and the width equality. The map $$w\longmapsto
\left(\|y+z(w)\|-\|y+z(-w)\|,\ 
      \|y-z(w)\|-\|y-z(-w)\|\right)$$ is continuous and odd into $\mathbb R^2$. Borsuk–Ulam gives a zero.

For a general norm, apply the result to $\|v\|_\epsilon=\|v\|+\epsilon|v|$, a strictly convex norm, for positive $\epsilon$ tending to zero. The strict input inequality persists. Witnesses $z_\epsilon$ are bounded since $\|z_\epsilon\|\le\|y\|_\epsilon$; along a convergent subsequence the three identities pass to the limit. Finally $\ell_\infty^4$ fails the parallelogram law on the first two coordinate vectors. ◻



#### Scope and related work.

The universal dimension threshold is sharp: Fochi and Viola themselves give $\ell_\infty^3$ as a counterexample to (C) in Example 2. They also prove that inner-product norms satisfy (C), and that (C) implies their functional-equation conclusions. We answer the characterization question; we do not classify the three-dimensional spaces satisfying (C). The 2013 paper is the earliest verified source for the exact question here.

# AI Usage

OpenAI Dot developed the fiber-width and antipodal-map construction, its strict-norm approximation, and this exposition.

# AI Reviewers

A separate OpenAI Dot research agent checked the original formulation, the width-level topology and oddness, the limiting argument, the authors’ three-dimensional example, and the later literature.





Fochi, Margherita, and Gabriella Viola. 2013. “Remarks on the Conditional Quadratic and the Conditional D’Alembert Functional Equations on Particular Normed Spaces.” *Abstract and Applied Analysis* 2013: 1–6. <https://doi.org/10.1155/2013/878543>.




