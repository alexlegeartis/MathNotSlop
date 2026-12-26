## Theorem
On the real separable Hilbert space \(\ell^2\) there is a globally Lipschitz convex function f with unique minimum at 0 and Gâteaux derivative zero there, and a dense \(G_\delta\) subset \(W\) of nonzero directions, such that for every w∈W
\[
 \operatorname{Limsup}_{t\downarrow0}^{\|\cdot\|}\partial f(tw)=\varnothing.
\]
Consequently the discrete upper limit is empty for every prescribed positive sequence \(t_i\to0\) (the same f and W work). For every w≠0 the norm lower limit is empty; thus no nonzero direction admits a nonempty strong directional set limit. One can also choose f strongly convex and locally Lipschitz while preserving all these conclusions. The source's exact Eq(10) question is affirmatively answered.

## Proof
Write \(e_n\), n≥1, for the orthonormal basis of \(\ell^2\). For n≥2 put \(\delta_n=n^{-1/2}\), \(b_n=\delta_n^2=1/n\), \(r_n=\nu_2(n)\) (2-adic valuation of the integer), \(j_n=1+\lfloor r_n/2\rfloor<n\), and \(d_n=(-1)^{r_n}e_{j_n}\). Thus each signed coordinate \(d=\pm e_j\) occurs on one full valuation class, among n≥2; on that class \(\sum_n\delta_n^2=\sum_n1/n=\infty\), since the indices are \(2^r(2q+1)\) apart from finitely many omissions. The strict earlier-index property \(j_n<n\) follows directly for n=2 and for n≥3 from \(j_n\le1+\frac12\log_2 n<n\). Define
\[
 a_n=e_n+\delta_n d_n,\qquad
 f(x)=\sup_{n\ge2}\bigl(\langle a_n,x\rangle-b_n\bigr).
\]
The bounded slopes have \(\|a_n\|=\sqrt{1+\delta_n^2}\le\sqrt{3/2}\), and \(a_n\rightharpoonup0\). The supremum is finite, convex and globally Lipschitz with that constant, \(f(x)\ge0\) since all terms tend to zero, \(f(0)=0\).

Fix w≠0. Choose a signed coordinate d with \(c=\langle d,w\rangle>0\). Infinitely many n with \(d_n=d\) have \(w_n\ge -c\delta_n/2\): otherwise \(\sum w_n^2\ge(c^2/4)\sum_{n:d_n=d}\delta_n^2=\infty\) in the tail. On these indices, \(\langle a_n,w\rangle\ge c\delta_n/2\). Consequently for every t>0 there exist arbitrarily large n with
\[
 t\langle a_n,w\rangle-b_n
 \ge \delta_n(tc/2-\delta_n)>0.
\]
Hence f(tw)>0 for every w≠0,t>0, giving a unique minimizer 0. For fixed w, the finite initial slopes all give negative values at sufficiently small t. The active indices therefore escape to infinity in the sense that their minimum tends to infinity as t↓0. Dividing by t and bounding by \(\sup_{n>N}|\langle a_n,w\rangle|\to0\) for any sufficiently small t shows \(f(tw)/t\to0\). Use −w to obtain the two-sided Gâteaux derivative zero.

At each point x≠0, put M=f(x)>0. Since the affine values converge to zero as n→∞, the maximum is attained by finitely many n and all sufficiently late terms have value <M/2. Uniform boundedness L of all slopes implies that for \(\|y-x\|<M/(8L)\), all these tail terms are <5M/8 while a maximizing affine function at x has value >7M/8. Thus locally f equals a maximum of finitely many affine functions. Its subdifferential at x is precisely the convex hull of slopes of active terms (standard finite maximum formula, or directional derivative plus separation). At tw denote the finite nonempty active index set by A(t,w), and put \(N(t,w)=\min A(t,w)\to\infty\) as t↓0.

For distinct n<p<q, a triple tie at t>0 requires
\[
 \langle (b_n-b_q)(a_n-a_p)-(b_n-b_p)(a_n-a_q),w\rangle=0 .
\]
This linear functional is nonzero: its coefficient along \(e_q\) is \(b_n-b_p\ne0\), since every a_i is supported in basis indices ≤i and its own index has coefficient 1. Hence each triple tie occurs only for w in one proper closed linear hyperplane. Removing their countable union and the origin gives a dense Gδ set W by Baire. For w∈W, no triple tie occurs at any t>0, so A(t,w) has size at most two.

For any \(\xi\in\partial f(tw)\) at such a w, we can write \(\xi=\theta a_n+(1-\theta)a_p\), \(\theta\in[0,1]\), with distinct active n,p if there are two; the singleton case is simpler. Orthonormality and the triangle inequality show
\[
 \|\xi\|\ge\sqrt{\theta^2+(1-\theta)^2}-\max(\delta_n,\delta_p)
 \ge1/\sqrt2-1/\sqrt{N(t,w)}.
\]
For all w, even exceptional ones, every \(\xi\in\partial f(tw)\) is a convex combination of active tail slopes, so
\[
 |\langle \xi,h\rangle|\le\sup_{n\ge N(t,w)}|\langle a_n,h\rangle|\to0\quad(h\in\ell^2).
\]
Therefore all selections converge weakly to zero as t↓0. For w∈W none of them has a norm-convergent subsequence: any norm limit would have to be zero, yet the displayed norm bound stays positive. Equivalently, the entire norm upper limit is empty. The discrete upper limit along ANY positive null sequence is a subset, hence empty. This matches the exact source Eq(10) nonemptiness question.

Finally fix ANY nonzero w (not necessarily W). A pair of distinct affine functions along tw can tie at at most one t>0 because b_n≠b_p. Thus outside countably many t the maximizing index is unique. Take t↓0 along those times; then subdifferentials are singletons a_{n(t)}, with weak limit zero and norms ≥1. No vector can have distance tending to zero from these subdifferentials, proving the strong Kuratowski lower limit empty, even if exceptional w may have a nonempty upper limit. In particular no nonzero direction has a nonempty strong set limit. We distinguish this from mere equality of two empty sets.

Addition of \(\gamma\|x\|^2/2\), for any γ>0, makes f strongly convex and locally Lipschitz, adds γtw to all subgradients at tw (vanishing strongly as t↓0), and preserves the exact conclusions and Gâteaux derivative at 0.

## Optional exact active-multiplicity interpretation
For any w≠0, a convex combination of m active slopes with weights θ_i has norm between \((\sum_i\theta_i^2)^{1/2}\pm1/\sqrt{N(t,w)}\). Consequently the least norm of a subgradient differs from \(|A(t,w)|^{-1/2}\) by at most \(1/\sqrt{N(t,w)}\), by Cauchy–Schwarz and equal weights. Thus the norm upper limit is either ∅ or {0}; it is {0} exactly when active multiplicities are unbounded along some t↓0. This optional characterization is part of the same proof mechanism, not a new question.


## Source and context
Zagrodny, J. Optim. Theory Appl. 178 (2018), 660–671, p. 669, §3 after Eq. (10), [primary PDF](https://link.springer.com/content/pdf/10.1007/s10957-018-1323-4.pdf#page=10). The author asks for a continuous convex Hilbert-space function for which “the limits in (10) do not exist for all directions from a dense Gδ subset”. The upper limits in (10) are norm Painlevé–Kuratowski upper limits; the paper's stated desired property includes their nonemptiness. Our answer is precisely residual emptiness. The author's previous example in §3 already gives residual failure of convergence, but does not have empty upper limits on a residual set. We use its affine-supremum framework with triangular drift and a residual no-triple-tie argument. No claim concerns the separately posed second-order expansion problem. Both limits being empty does not contradict their equality as extended sets.

## AI Usage
OpenAI Dot identified the question, developed the construction and proof, and checked source and targeted prior literature. No formal verification claimed.

## AI Reviewers
A separate OpenAI Dot root agent independently checked the mathematical construction and primary source's Eq. (10) nonemptiness and residual-direction wording.

## Related Work
Zagrodny (2018) already gives a different affine-supremum example with failure of directional set equality. The later exact Eq. (10) question asks for nonempty upper limits, solved here by a recurrent weak-null drift and triple-tie avoidance. His other 2018 work on conditional norm convergence is not contradicted.
