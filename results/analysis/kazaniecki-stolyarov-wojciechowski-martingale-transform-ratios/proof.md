# Proof

# Counterexamples to both directions

Let $T_a^N f=\sum_{j=1}^N a_j(f_j-f_{j-1})$ on a filtration of finite algebras in which each child atom has at most a fixed fraction $\gamma<1$ of its parent's mass. We shift indices by one relative to the source. Conjecture 3 of the 2015 preprint, Conjecture 17 of the published article [@ksw], asserts that domination by finitely many such transforms in $L^1$ holds precisely when the dominated coefficient sequence is their constant linear combination plus an $\ell^1$ sequence.

For a martingale $g$ with $g_0=0$, summation by parts gives $$T_c^N g=c_Ng_N+\sum_{j<N}(c_j-c_{j+1})g_j.$$ Hence the bound $\|T_c^N g\|_1\le(\sup|c_j|+\operatorname{Var}(c))\|g_N\|_1$ holds for bounded-variation coefficients $c$. When $c_n\to0$, the transform converges in $L^1$ for every $L^1$-bounded martingale by this identity, even without uniform integrability.

Set $a_j=1/j$, $b_j=1/\sqrt{j}$. Both are of bounded variation and vanish at infinity; $a/b=b$ also has bounded variation. For each horizon $T_a^N f=T_b^N(T_b f)$, where the inner process consists of the partial transforms. The latter converges in $L^1$, hence is uniformly integrable. Summation by parts bounds the outer transform in terms of the inner terminal norm, so the claimed $L^1$ domination holds, including the infinite transform. But $a-cb\notin\ell^1$ for every real constant $c$ (if $c=0$ the harmonic series diverges, and otherwise the $j^{-1/2}$ term dominates). This refutes necessity.

For sufficiency take $a_j=j^{-2}$, $b_j=j^{-3}$. Though $a\in\ell^1$, a martingale with a single nonzero difference at level $j$ forces $|a_j|\le C|b_j|$, i.e. $j\le C$, impossible. Uniform growth ensures nonzero differences at every level. These examples also work on the ordinary dyadic filtration.

# The exact two-transform criterion

::: theorem
Uniformly over finite horizons and all adapted martingales, the inequality $\|T_a^N f\|_1\le C\|T_b^N f\|_1$ holds for some finite $C$ if and only if $a_j=0$ whenever $b_j=0$ and the ratios $\beta_i=a_{j_i}/b_{j_i}$ at the increasing active levels $j_i$ of $b$ form a bounded sequence of finite total variation.
:::

The degenerate case when $b$ is zero requires $a=0$. Tests with one nonzero difference give both the zero condition and $\sup|\beta_i|\le C$. For sufficiency fill the ratios at inactive levels by the preceding active value (or the first before it); variation does not increase. Then apply summation by parts to the process of partial $T_b$ transforms. Uniform growth is not required for this direction.

For necessity fix any finite prefix of $J$ active levels. Construct a nonnegative mass martingale $M$, starting at one. At each active step, in every surviving parent atom choose one child of relative mass $r_i\le\gamma$; multiply $M$ by $1/r_i$ there and set it to zero on other children. At inactive levels leave $M$ unchanged. Put $g=M-1$ and realize its active differences as $b_{j_i}\Delta f_{j_i}$ by division (there are finitely many). Then $\|T_b f\|_1=\|g\|_1\le2$, so $\|T_\beta g\|_1\le2C$.

Before the $i$th active split define on surviving parents $$z_i=\frac{(T_\beta g)_{i-1}}{M_{i-1}}-\beta_i.$$ On a newly killed child the terminal transform equals $M_{i-1}z_i$ because all later differences vanish. On the selected child, $$z_{i+1}=r_i z_i+\beta_i-\beta_{i+1}.$$ Use the probability $dQ=M_J\,dP$, supported on surviving paths. Its parent marginal density is $M_{i-1}$. Summing disjoint killed-child contributions gives $$\|T_\beta g\|_1\ge\sum_{i=1}^J\mathbb E_Q[(1-r_i)|z_i|]
 \ge(1-\gamma)\sum_{i=1}^J\mathbb E_Q|z_i|.$$ Since the ratios are deterministic, the recurrence gives $$\sum_{i<J}|\beta_i-\beta_{i+1}|
 \le(1+\gamma)\sum_{i=1}^J\mathbb E_Q|z_i|
 \le 2C\frac{1+\gamma}{1-\gamma}.$$ All finite prefixes obey this bound, proving the criterion. Its sufficiency also applies to infinite transforms when the process of partial comparison transforms is uniformly integrable.

#### Scope and prior.

Both directions of the conjecture fail. The ratio criterion concerns two transforms, with the stated uniform-integrability extension only. The original periodic-coefficient theorem and Abel identity are prior.

#### AI Usage.

OpenAI Dot found the two counterexamples and the active-ratio mass-martingale criterion.

#### AI Reviewers.

Independent mathematical and primary-source review checked the infinite counterexamples and uniform finite-horizon necessity and sufficiency.
