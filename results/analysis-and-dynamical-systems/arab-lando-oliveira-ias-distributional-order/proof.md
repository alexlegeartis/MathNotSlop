# The question

Arab, Lando and Oliveira (Arab, Lando, and Oliveira 2025, sec. 6.3) write:

> *From a practical point of view, a simple characterization of the IAS order, described in distributions terms, seems unavailable and remains an open problem.*

For nonnegative random variables $X,Y$, write $X\ge_{\mathrm{ias}}Y$ if $\mathbb E f(X)\ge\mathbb E f(Y)$ for every nondecreasing nonnegative $f$ with $f(0)=0$ and $f(x)/x$ nonincreasing on $x>0$. Write $F,G$ for the distribution functions and set $$H(t)=G(t)-F(t)=\Pr(X>t)-\Pr(Y>t),\qquad D=H(0).$$

# The case of equal atoms at zero



**Theorem 1**. *If $\Pr(X=0)=\Pr(Y=0)$ then $X\ge_{\mathrm{ias}}Y$ if and only if $H\ge0$, that is, $X$ stochastically dominates $Y$.*





*Proof.* For $0<a<b$, the function zero at the origin and equal to $\max(a,\min(x,b))$ at $x>0$ is admissible. Its expectation difference is $aD+\int_a^b H(t)\,dt$. If $D=0$, a negative value of the right-continuous function $H$ makes this difference negative on a short interval. Conversely, stochastic dominance compares the expectations of every nondecreasing test. If continuity at zero is required, join the origin linearly to the same test at $\varepsilon<a$ and pass to the limit. ◻



Thus for the uniform order statistics $B_{i:n}$ and $B_{j:m}$ the criterion is $$B_{i:n}\ge_{\mathrm{ias}} B_{j:m}
 \quad\Longleftrightarrow\quad i\ge j\ \text{and}\ n-i\le m-j.$$ Necessity follows from the distribution-function powers $x^i$ near zero and upper-tail powers $(1-x)^{n-i+1}$ near one; under both inequalities the ratio of the two beta densities is nondecreasing, giving stochastic dominance (Arab, Oliveira, and Wiklund 2021). In the numerical example of (Arab, Lando, and Oliveira 2025, sec. 6.3), $i=70,n=200,j=8,m=70$. All $1{,}000$ sampled tests passed, which the authors described only as an indication. In fact on $[0.9,0.95]$ the upper tail of $B_{70:200}$ is at most $2^{200}(1-t)^{131}$ by a union bound, whereas that of $B_{8:70}$ is at least $(1-t)^{63}$ by requiring the first $63$ samples to exceed $t$. As $2^{200}10^{-68}<1$, the clipped test with $(a,b)=(0.9,0.95)$ proves failure directly.

# General distributions

The distinction between the two orders is real for unequal atoms at the origin (Arab, Lando, and Oliveira 2025, sec. 6.2). Write $z_+=\max(z,0)$.



**Theorem 2**. *There is a unique locally absolutely continuous solution on $(0,\infty)$ to $$xR'(x)=-(R(x)-H(x))_+,\qquad R(0+)=D.$$ It is nonincreasing and bounded. Then $$X\ge_{\mathrm{ias}} Y\quad\Longleftrightarrow\quad
 R(x)\ge0\ \text{for all }x>0\quad\Longleftrightarrow\quad R(\infty)\ge0 .$$*





*Proof.* Start at $a>0$ with $R_a(a)=D$ and solve the ordinary integral equation on compact positive intervals: the right side is measurable and locally Lipschitz in the state. The solution decreases and stays above $\min(D,\inf_{a\le t\le x}H(t))$ up to $x$. Starting earlier can only decrease the solution at later points by scalar comparison. The limit as $a\downarrow0$ solves the equation on each positive compact interval by dominated convergence. The barrier and right continuity of $H$ at zero give the required boundary value. The absolute difference between any two solutions cannot increase, since the right side is nonincreasing in the state. Sending the starting point to zero gives uniqueness.

Take a positive test on $[a,b]$ normalized by $f(a)=1$ and flat on the positive half-line outside this interval. On $[a,b]$ its defining conditions are precisely $f'(x)=u(x)f(x)/x$ almost everywhere, with $0\le u\le1$. Indeed the inequalities $f(x)\le f(y)\le(y/x)f(x)$ for $0<x\le y$ give local Lipschitz continuity; conversely the derivative condition implies monotonicity of $f$ and $-f(x)/x$. Define $$S_f(x)=\frac{D+\int_a^x H(t) f'(t)\,dt}{f(x)}.$$ Then $S_f(a)=D$ and $xS_f'=u(H-S_f)\ge-(S_f-H)_+$. Thus $S_f\ge R_a$, with equality throughout for $u(x)=\mathbf1_{\{R_a(x)>H(x)\}}$ and $f(x)=\exp(\int_a^x u(t)\,dt/t)$. Integration against the tails gives $\mathbb E f(X)-\mathbb E f(Y)=f(b)S_f(b)$. Nonnegativity for every such test is therefore equivalent to $R_a(b)\ge0$. This holds for all $a,b$ exactly when the decreasing limit $R$ is nonnegative.

Every admissible nonzero test is positive everywhere on $(0,\infty)$, by the two monotonicity conditions. First truncate it above by $M$, then clamp its positive argument to $[a,b]$, retaining value zero at the origin. These are admissible and after normalization are of the type just tested. Dominated convergence removes the clamp; monotone convergence removes $M$, allowing extended nonnegative expectations. Where necessary the possible jump at zero is removed by linear interpolation on $[0,\varepsilon]$ and a bounded limit. Monotonicity of $R$ yields the last equivalence. ◻



# A finite recursion

Let $z_1<\cdots<z_k$ be the pooled positive support of two finitely supported laws, and set $d_i=\Pr(X=z_i)-\Pr(Y=z_i)$. For $k>0$ compute $$V_k=d_k,\qquad V_i=d_i+
 \min\!\left(V_{i+1},\frac{z_{i+1}}{z_i}V_{i+1}\right)
 \quad(i=k-1,\ldots,1).$$ Then $X\ge_{\mathrm{ias}}Y$ if and only if $V_1\ge0$. When $k=0$ the laws coincide. Indeed the consecutive ratios $f(z_{i+1})/f(z_i)$ in a nonzero test run independently over $[1,z_{i+1}/z_i]$. Every choice extends by linear pieces with nonnegative slopes and intercepts and by constant positive tails (set $f(0)=0$). Thus $V_i$ is the smallest remaining signed payoff after normalizing $f(z_i)=1$. Minimizing over the next ratio proves the recursion. Keeping the minimizing ratios recovers a witnessing test.

# Related work

The original paper gave an infinite family of distributional inequalities for absolutely continuous laws and proposed random tests as a heuristic (Arab, Lando, and Oliveira 2025, arXiv version, Theorem 6.9). The comparison for beta laws in the usual stochastic order is classical (Arab, Oliveira, and Wiklund 2021). The new statements here concern the reduction to that order for equal atoms and the distribution-only criterion for all nonnegative laws.

# AI Usage

OpenAI Dot developed the clipped test, the scalar comparison argument and finite recursion, and checked the reported simulation parameters against the source.

# AI Reviewers

A separate OpenAI Dot reviewer checked admissibility, the right-continuous tail witness, the singular initial condition and attainment in the scalar comparison, the atomic recursion, and the original question and example. No independent human or proof-assistant verification is represented.





Arab, Idir, Tommaso Lando, and Paulo Eduardo Oliveira. 2025. “Inequalities and Bounds for Expected Order Statistics from Transform-Ordered Families.” *Journal of Applied Probability* 62: 1216–34. <https://doi.org/10.1017/jpr.2024.121>.





Arab, Idir, Paulo Eduardo Oliveira, and Tilo Wiklund. 2021. “Convex Transform Order of Beta Distributions with Some Consequences.” *Statistica Neerlandica* 75: 238–56. <https://doi.org/10.1111/stan.12233>.




