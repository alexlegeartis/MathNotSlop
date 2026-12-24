# The original question

In [@mv1981 Sect. 1.4, following Eq. (1.7)], Mandelbaum and Vanderbei ask if a stopping point $\nu$ is predictable whenever $$\mathbb E M_\nu\leq\mathbb E M_0$$ for every nonnegative supermartingale $M$ indexed by their partially ordered parameter set. Their Sect. 2.1 assumes a countable locally finite poset with a least point $0$, an increasing family of sigma-algebras, and finitely many direct successors of each point. Their optional sampling lemma gives one implication. We prove its converse by applying an indicator-payoff reachability envelope.

Let $S$ be any countable poset with least point $0$, and let $(\mathcal F_s)_{s\in S}$ be increasing. A stopping point is an almost surely $S$-valued map $\nu$ with $\{\nu=s\}\in\mathcal F_s$. Write $$\mathcal F_\sigma=\{A:A\cap\{\sigma=s\}\in\mathcal F_s\text{ for every }s\}.$$ A strategy is a sequence of stopping points $\sigma_0=0$, $\sigma_{j+1}\geq\sigma_j$, with $\sigma_{j+1}$ measurable with respect to $\mathcal F_{\sigma_j}$. A policy stops the strategy at a stopping time $\tau$ for this increasing filtration. A stopping point is predictable if it equals $\sigma_\tau$ almost surely for an almost surely finite policy. A finite-horizon policy has a deterministic finite bound on $\tau$. These are the conventions of [@mv1981], with the additional possibility of infinite policies assigned zero payoff on $\tau=\infty$.

::: theorem
**Theorem 1**. *For any such countable poset and stopping point $\nu$, define $$d(\nu)=\inf_{\alpha}\Pr(\alpha\ne\nu),$$ where $\alpha$ ranges over outcomes of finite-horizon predictable policies. Then $$d(\nu)=\max_{0\leq M_s\leq1,\ M\ \mathrm{supermartingale}}
   \bigl(\mathbb E M_\nu-\mathbb E M_0\bigr).
\tag{1}$$ Thus the universal optional sampling inequality is equivalent to $\nu$ lying in the convergence-in-probability closure of predictable points. If $S$ is locally finite, the best reachability probability is attained by a greedy policy (allowing zero-payoff failure at infinity), and the universal inequality implies that $\nu$ itself is predictable.*
:::

# An exact reachability dual

Set $Z_s=\mathbf 1_{\{\nu=s\}}$ and $B_s=\mathbb E[\mathbf 1_{\{\nu\geq s\}}\mid\mathcal F_s]$. The process $B$ is a nonnegative supermartingale by nested upper events and the tower property, and $0\leq Z_s\leq B_s\leq1$. Put $$X^{(0)}_s=Z_s,\qquad
 X^{(n+1)}_s=\max\left(Z_s,\sup_{u>s}\mathbb E[X^{(n)}_u\mid\mathcal F_s]\right)$$ with empty supremum zero. The recursion is increasing in $n$ and bounded by $B_s$. All suprema are countable, and conditional monotone convergence gives the limit $X_s$ and its exact Bellman equation. In particular it is a bounded nonnegative supermartingale on all comparable pairs, and $X_\nu=1$ almost surely.

We claim $\mathbb E X^{(n)}_0$ is the supremum of the probability of reaching $\nu$ by policies with at most $n$ moves. The upper bound follows by backward conditional induction from the recursion. For the reverse inequality, at state $s$ with $j$ steps left, stop if $Z_s=X_s^{(j)}$; otherwise choose the first strict successor in a fixed enumeration with conditional continuation value within $\varepsilon/n$ of the supremum. At $j=0$ stop. Backward induction gives conditional success probability at least $X_s^{(j)}-j\varepsilon/n$. Taking $\varepsilon\downarrow0$ proves the claim. The countable choices are measurable.

For clarity, every selected state-dependent map $d_s$ is $\mathcal F_s$-measurable, with $d_s\geq s$. If $\sigma$ is a stopping point, then $\sigma'=d_\sigma$ satisfies $$\{\sigma'=u\}=\bigcup_{s\leq u}\{\sigma=s\}\cap\{d_s=u\}\in\mathcal F_u .$$ Also $\sigma'$ is measurable for $\mathcal F_\sigma$, and $\mathcal F_\sigma\subset\mathcal F_{\sigma'}$ follows by the same splitting argument. These are valid strategies; the stopping decisions are made in the current sigma-algebra.

Monotone convergence now gives $$\mathbb E X_0=\sup_\alpha\Pr(\alpha=\nu)=1-d(\nu).$$ Since $X_\nu=1$, using $M=X$ proves the lower bound in (1) and attainment on the supermartingale side. Conversely for every $0\leq M\leq1$ and every finite-horizon policy, ordinary optional sampling applied to $M_{\sigma_j}$ gives $$\mathbb E M_\nu-\mathbb E M_0
 \leq\mathbb E(M_\nu-M_\alpha)\leq\Pr(\nu\ne\alpha).$$ The supermartingale property along the strategy follows by partitioning on $\{\sigma_j=s,\sigma_{j+1}=u\}$ and using conditional sampling at the two comparable deterministic states. Taking the infimum proves (1).

If $d=0$, choose policies with error probabilities tending to zero. A subsequence matches $\nu$ eventually almost surely, so Fatou's lemma gives $\mathbb E M_\nu\leq\liminf\mathbb E M_\alpha\leq\mathbb E M_0$ for every nonnegative supermartingale, not merely bounded ones. The converse follows from (1). The definition $d=0$ is exactly the convergence-in-probability closure of finite-policy outcomes under the discrete metric on $S$. Every almost surely finite policy is approximated by its finite-horizon truncations, so the same closure results for predictable points.

# Local finiteness gives exact predictability

Suppose every interval $[s,u]$ in $S$ is finite. Enumerate the strict successors $u_j>s$. For each outcome only finitely many of these can satisfy $u_j\leq\nu$, since $[0,\nu]$ is finite. Thus the tail-union indicators of the events $\nu\geq u_j$ decrease to zero. Conditional continuity from above gives $$\mathbb E[X_{u_j}\mid\mathcal F_s]
 \leq\Pr(\nu\geq u_j\mid\mathcal F_s)\longrightarrow0$$ almost surely. Hence every positive continuation supremum in the Bellman equation for $X_s$ is attained, even with infinitely many immediate successors.

Starting at zero, stop at $s$ when $Z_s=1$ or $X_s=0$; otherwise choose the first strict successor attaining the maximum. Countability permits simultaneous almost-sure choices, with arbitrary legal choices on a null exception. After the first stopping trigger, freeze the strategy. Let $\tau$ denote that first trigger time, possibly infinite. The measurable selection argument above makes $\tau$ a stopping time. Splitting by the current and next states, the Bellman equality shows that the bounded process $X_{\sigma_j}$ is a martingale (including the frozen steps). Similarly $$B_{\sigma_j}=\mathbb E[\mathbf1_{\{\nu\geq\sigma_j\}}\mid\mathcal F_{\sigma_j}].$$ On $\{\tau\leq j\}$, $X_{\sigma_j}=Z_{\sigma_\tau}$. The remaining expectation is bounded by $$\mathbb E[\mathbf1_{\{\tau>j\}}X_{\sigma_j}]
 \leq\Pr(\tau>j,\nu\geq\sigma_j)\longrightarrow0.$$ The convergence follows pointwise from strict movement until stopping and the finite interval $[0,\nu]$. Therefore $\mathbb E X_0=\Pr(\tau<\infty,\sigma_\tau=\nu)$. This is the maximal hit probability, even allowing failure at infinity. If the universal sampling inequality holds, (1) forces $d=0$, so the greedy policy stops at $\nu$ almost surely. This proves the converse in the original setting, without its finite-branching restriction.

# Why local finiteness matters

Let $S$ have least point $0$, incomparable middle points $m_n$ ($n\ge1$) and two incomparable maxima $a,b$, with $0<m_n<a,b$. On a probability space take a fair bit $\theta$ and independent bits $E_n$ with probabilities $2^{-n-1}$ of one. Let $\mathcal F_0$ be trivial, $\mathcal F_{m_n}=\sigma(\theta\oplus E_n)$, and $\mathcal F_a=\mathcal F_b$ the full sigma-algebra. Define $\nu=a$ if $\theta=0$ and $\nu=b$ otherwise. This is a stopping point. Any predictable policy chooses a fixed first nonzero state from zero (if any), and if it chooses a middle point it must choose a maximum with only the noisy bit. Since every error probability is positive, no such policy reaches $\nu$ almost surely. But policies going through $m_n$ and following its signal have error $2^{-n-1}$, tending to zero. Thus $d=0$, and the universal optional sampling inequality holds without exact predictability. The counterexample is height two but not locally finite.

# Scope and priority {#scope-and-priority .unnumbered}

The original Snell-envelope theory and optional sampling implication are from [@mv1981]; the contribution here is the indicator reachability application, exact converse, quantitative dual and closure phenomenon. The older results on conditions making all stopping points predictable, and on Markov strategies, ask different questions. The later monograph of Cairoli and Dalang [@cd1996] includes accessibility and stochastic stopping theory; the relevant full chapters were not accessible in this screening, so we cannot exclude a later equivalent result there. A targeted literature and catalogue search, including the official 83,839-entry Left to Solve export, found no exact matching converse. No exhaustive priority claim.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the reachability envelope, exact duality, local-finiteness argument and noisy-bit counterexample, and checked the primary questions and available related literature.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI mathematical reviewer checked the original definitions and question, measurable strategies, finite-horizon dual proof, greedy attainment and sharpness example.
