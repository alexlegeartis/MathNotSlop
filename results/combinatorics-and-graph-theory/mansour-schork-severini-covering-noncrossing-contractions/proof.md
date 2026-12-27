::: slopquestion
What is the asymptotic behavior of the number of edges that cover other edges in noncrossing normal ordering of $(a(a^\dagger)^r)^n$ as $n\to\infty$?
:::

A contraction is a noncrossing partial matching of the word $(AB^r)^n$ with arcs from $A$ to later $B$. Let $X$ count arcs strictly containing at least one other arc, not nested pairs. Put $F(x,u)=\sum_{n\ge0}x^n\sum_Mu^{X(M)}$.

::: theorem
**Theorem 1**. *With $t=xF$, $$F=H(x,t,u)=1+t(1+ut)^r+t\frac{1-ux}{1-x}\sum_{j=0}^{r-1}(1+ut)^j.$$ For fixed $r\ge1$, under uniform contractions, with $\rho=r^r/(r+1)^{r+1}$, $$\mathbb EX_n=\mu_r n+O(1),\qquad
\mu_r=\frac{r^2\rho}{(r+1)(1-\rho)},\qquad
\operatorname{Var}X_n=\sigma_r^2n+O(1),\quad\sigma_r^2\ge\rho^3/6.$$ Moreover $(X_n-\mu_r n)/\sqrt{\sigma_r^2n}\Rightarrow N(0,1)$, with the exact variance derivative specified below.*
:::

# Truncated blocks

For $0\le j\le r$ let $F_j$ count contractions of $(AB^r)^{m-1}AB^j$, $m\ge1$, marked by $x^m u^X$, so $F=1+F_r$. Set $C_j=uF_j+(1-u)x/(1-x)$, weighting such a word's contraction by an additional $u$ exactly when it has an arc. Inspect the first $A$. If it is unmatched or joined within its own block, the contribution is $(1+j)x$ for a one-block word or $(r+1)xF_j$ otherwise. If joined to the $b$-th $B$ of a later block, the interior after the unmatched initial $B$'s is a nonempty truncated-block contraction counted by $C_{b-1}$, since the outer arc covers exactly when that interior contains an arc. Noncrossing separates interior and suffix. The suffix is either a nonempty word with final truncated block $j$, or empty when the selected block is last ($b\le j$). Thus $$F_j=(1+j)x+(r+1)xF_j+x\sum_{b=1}^r C_{b-1}F_j+x\sum_{b=1}^j C_{b-1}.$$ All decompositions are reversible; unused $B$'s of the initial and terminal fragments cannot match to a later $A$. Put $D=1-(r+1)x-x\sum_{b=1}^r C_{b-1}$. The equations give $DF_r=1-D$, so $D=1/F$, and $F_0=xF=t$. Subtract consecutive equations: $$F_j=(1+ut)F_{j-1}+t\frac{1-ux}{1-x}.$$ Iterating recovers $H$ and formal uniqueness follows since $t=xF$. At $u=1$, $F=(1+xF)^{r+1}$, recovering the known total by Lagrange inversion.

# Singularity and moments

Put $P(x,t,u)=t-xH(x,t,u)$. At $u=1$, the unique nonzero finite characteristic point $P=P_t=0$ is $(\rho,\tau)$ with $\tau=1/r$ and $\rho$ as above. The derivatives $P_x=-(1+\tau)^{r+1}$ and $P_{tt}=-\rho r(r+1)(1+\tau)^{r-1}$ are nonzero. The analytic implicit function theorem for the characteristic equations gives analytic functions $\rho(u),\tau(u)$ near 1. The branch at $x=0$ is regular. It has a nonzero square-root coefficient at $x=\rho$, by the nonzero derivatives. Uniform analytic perturbation is valid in a dented disk of radius $R\in(\rho,1)$: the unperturbed branch is regular away from its unique characteristic point, finitely many local implicit charts continue it on the compact complement, and the local quadratic expansion continues at the moving characteristic point. Thus standard uniform algebraic singularity transfer [@fs] gives $$[x^n]F(x,u)=c(u)\rho(u)^{-n}n^{-3/2}(1+O(n^{-1}))$$ for complex $u$ near 1, with analytic nonzero $c(u)$. The quasi-power exponent is $\Lambda(s)=\log\rho-\log\rho(e^s)$. Analytic differentiation gives mean $n\Lambda'(0)+O(1)$ and variance $n\Lambda''(0)+O(1)$. The variance is exactly specified by derivatives of the characteristic equations: $$\sigma_r^2=-\rho''(1)/\rho-\rho'(1)/\rho+(\rho'(1)/\rho)^2.$$ In particular $\rho'=-P_u/P_x$, $\tau'=-(P_{tx}\rho'+P_{tu})/P_{tt}$, and $\rho''$ follows by differentiating $P=0$ twice, with $P_t=0$. These derivatives are of the finite algebraic system. For the mean, $-\rho'/\rho=H_u/H$ since $H_x=0$ at $u=1$ with $t$ fixed. Set $b=1+\tau$. The expression for $H$ can be written $$1+t(1+ut)^r+[(1+ut)^r-1]\frac{1-ux}{u(1-x)}.$$ Differentiating at $(\rho,\tau,1)$ gives $H_u=b^r-(b^r-1)/(1-\rho)=(1-\rho b^r)/(1-\rho)$. Since $\rho b^r=1/(r+1)$ and $1/H=r\rho$, the stated mean follows.

# Positive variance

Partition the blocks into disjoint triples. In each triple consider the two patterns $$\{(A_1,B_1),(A_2,B_2)\}\quad\text{or}\quad\{(A_1,B_3),(A_2,B_2)\},$$ where $B_i$ is the first creation position of its block. In both patterns all other positions in the triple are unmatched, and no arc is incident from outside. Both are legal, and the second has exactly one more covering arc. An exterior arc spanning the triple covers an arc in either pattern, so toggling affects no external statistic or another triple's eligibility. The commuting involutions partition all contractions into orbits with $k$ eligible triples, each of size $2^k$. On an orbit $X$ equals a constant plus $k$ independent fair Bernoulli variables. Its conditional variance is $k/4$. If $f_n=[x^n]F(x,1)$, deletion and reinsertion of either eligible triple pattern is a bijection with contractions of $n-3$ blocks, even when outside arcs span the insertion. The ratio $f_{n-3}/f_n$ tends to $\rho^3$, and $\mathbb Ek=2\lfloor n/3\rfloor f_{n-3}/f_n$. Total variance gives $$\operatorname{Var}X_n\ge\mathbb Ek/4=(\rho^3/6+o(1))n.$$ Thus the quasi-power has strictly positive variance. Taylor expansion of $\Lambda$ at zero in the characteristic-function scaling yields the claimed Gaussian limit.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the truncated-block decomposition, algebraic singularity perturbation, and local toggle argument. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent OpenAI Dot review checked the exact named statistic, recurrence, characteristic equations, mean derivative and conditional variance proof.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
