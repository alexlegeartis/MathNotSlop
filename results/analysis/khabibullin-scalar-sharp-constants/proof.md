# The scalar question

Let $n\ge2$ and $\alpha>1/2$. For nonnegative nondecreasing $s:(0,\infty)\to\mathbb R$, define $$As(t)=\int_0^1(1-u)^{n-1}s(tu)\,\frac{du}{u},
 \qquad
 J(s)=\int_0^\infty \frac{s(t)}{t(1+t^{2\alpha})}\,dt .$$ Write $J_*=J_*(n,\alpha)$ for the supremum of $J(s)$ over $As(t)\le t^\alpha$ for all $t>0$. After refuting the conjectured value, Bërdëllima (Bërdëllima 2018, end of Section 4) asks for sharp estimates and an explicit formula even if no closed form is available. We give such a formula in terms of finite linear programs, not a closed special-function expression. With $\rho=2\alpha$, this is the scalar supremum used in (Bërdëllima 2021, (18), (21)).

# Certified finite bounds

Set $$C=\frac{2^\alpha}{\int_{1/2}^1(1-u)^{n-1}\,du/u}.$$ Testing the constraint at $2x$ gives $s(x)\le Cx^\alpha$. Consequently the contributions to $J(s)$ over $(0,b)$ and $(b,\infty)$ are at most $Cb^\alpha/\alpha$ and $Cb^{-\alpha}/\alpha$, respectively. This bound also proves that the supremum is attained in the nondecreasing class: apply Helly selection on nested compact intervals and then dominated convergence to $J$ and to each individual constraint. If strict increase is imposed, the supremum is unchanged by mixing with an arbitrarily small positive multiple of a feasible power profile $t^\alpha$.

Fix $\varepsilon>0$, $r>1$, and an integer $k\ge2$. Set $x_j=\varepsilon r^j$ and $R=x_k$. Use coefficients $0\le s_0\le\cdots\le s_k$ with $s_j\le Cx_j^\alpha$. Let $S$ be zero below $\varepsilon$, equal to $s_j$ on $[x_j,x_{j+1})$, and equal to $s_k$ from $R$ onward. Choose $M\ge k$ so $T=x_M$ satisfies $$\log(T/\varepsilon)\ge1/\alpha,\qquad
 C R^\alpha\log(T/\varepsilon)\le T^\alpha.$$ Let $B$ be the optimum of the finite linear program maximizing $J(S)$ subject to $AS(x_j)\le x_j^\alpha$, $0\le j\le M$. The constraint coefficients are integrals of $(1-u)^{n-1}/u$ over clipped intervals with positive left limits; the objective coefficients use the antiderivative $\log t-\log(1+t^{2\alpha})/(2\alpha)$. Then $$r^{-\alpha}B\le J_*
 \le r^{2\alpha}B+\frac C\alpha
            \left(\varepsilon^\alpha+(r/R)^\alpha\right).$$ In fact $AS$ is nondecreasing. Between consecutive grid points the next constraint gives $AS(t)\le r^\alpha t^\alpha$. For $t<\varepsilon$ the constraint is trivial; for $t\ge T$, $$AS(t)\le C R^\alpha\log(t/\varepsilon)\le t^\alpha$$ since $\log(t/\varepsilon)/t^\alpha$ decreases there. Thus $r^{-\alpha}S$ is feasible. Conversely, flooring any feasible $s$ to the grid gives an admissible step function for the linear program. For $r\varepsilon\le t\le R$ this function is at least $s(t/r)$. Substituting $t=ru$ and using $1+(ru)^{2\alpha}\le r^{2\alpha}(1+u^{2\alpha})$, then removing the two tails, gives the stated upper bound.

For an explicit sequence take $\varepsilon=2^{-j}$, $r=1+1/j$, and $k\ge2$ least such that $R\ge2^j$. The bracket widths tend to zero, since $B\le r^\alpha J_*\le 2Cr^\alpha/\alpha$. Thus the finite programs recover the sharp value, with a priori error control. For computable parameters the finitely many coefficients can also be enclosed by rational intervals; rounding constraints outward and inward brackets the exact optimum. Convergence on the inward side follows by mixing with the zero vector to create slack in the rounded upper constraints, while leaving the order and nonnegativity constraints exact.

# Strict gap below the positive-part bound

Put $$f(t)=\frac{t^{n-1}As(t)}{(n-1)!},\qquad
 b(t)=\frac{t^{n-1+\alpha}}{(n-1)!},\qquad
 \phi(t)=\frac1{1+t^{2\alpha}},\qquad
 \psi(t)=(-1)^n\phi^{(n)}(t).$$ Then $f$ is the $n$-fold integral of $s(t)/t$ from zero. Integration by parts gives $J(s)=\int_0^\infty f(t)\psi(t)\,dt$; the envelope $Cx^\alpha$ bounds the $(j+1)$-fold integral by $O(t^{\alpha+j})$. The derivatives $\phi^{(j)}$ are $O(t^{-2\alpha-j})$ at infinity and, for $j\ge1$, $O(t^{2\alpha-j})$ at zero, so all boundary terms vanish.

The right side of Proposition 5, Eq. (42), of the frozen 2021 preprint (Bërdëllima 2021) is the upper estimate $\int_0^\infty b(t)\psi_+(t)\,dt$ from its Proposition 3. This estimate is not sharp. To see the strict gap, note that $\psi$ is positive sufficiently far out by its leading power. If it never took negative values, successive integration backwards from infinity would imply $\phi''\ge0$, impossible near zero for $2\alpha>1$. Analyticity on $(0,\infty)$ gives a sign-changing point $\tau>0$.

On $I=[\tau/2,3\tau/2]$, every feasible $f$ has the uniform derivative bound $$0\le f'(t)\le\frac{n-1}{t}f(2t)\le\frac{n-1}{t}b(2t),$$ by comparing the integral kernels defining $f'(t)$ and $f(2t)$. Let $H$ be the maximum of the last bound on $I$ and $b_0=\min_I b$. Choose closed positive-length intervals $I_+,I_-$ of the respective strict signs near the transition, with combined diameter at most $b_0/(4H)$. Either $f\ge b_0/4$ on $I_-$, or $f\le b_0/2$ on $I_+$. Hence every feasible $s$ satisfies $$\int b\psi_+-J(s)\ge
 \min\left\{\frac{b_0}2\int_{I_+}\psi,\
              \frac{b_0}4\int_{I_-}|\psi|\right\}>0 .$$ This excludes convergence to that value by any admissible sequence.

# Related Work and Scope

The original conjectured value was already refuted by Sharipov (Sharipov 2010) and, over the general counterexample range, by Bërdëllima (Bërdëllima 2018). The correction above addresses only the scalar Proposition 5 in arXiv:2105.04275v1. The later journal paper (Bërdëllima 2026) was not checked beyond its abstract; we make no assertion about its revised proof or about sharpness in the full geometric Paley problem.

# AI Usage

OpenAI Dot developed the geometric-mesh finite linear programs, proved the explicit error bounds and identified the uniform Lipschitz obstruction to the 2021 scalar sharpness claim.

# AI Reviewers

An independent OpenAI research agent checked the original scalar scope, the finite-program brackets and convergence, and the strict sign-transition loss for the 2021 preprint.





Bërdëllima, Arian. 2018. “On Khabibullin’s Conjecture about Pair of Integral Inequalities.” *Ufa Mathematical Journal* 10 (3): 117–30. <https://doi.org/10.13108/2018-10-3-117>.





———. 2021. “On Sharp Constants in Paley Problem for Plurisubharmonic Functions of Lower Order $\rho>1$.” <https://arxiv.org/abs/2105.04275v1>.





———. 2026. “Paley Problem for Plurisubharmonic Functions of Lower Order $\rho>1$.” *Studia Mathematica* 289: 53–77. <https://doi.org/10.4064/sm250422-31-7>.





Sharipov, Ruslan A. 2010. “A Note on Khabibullin’s Conjecture for Integral Inequalities.” <https://arxiv.org/abs/1008.0376>.




