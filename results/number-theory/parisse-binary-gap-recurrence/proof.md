# Refutation and correction of Parisse's binary-gap recurrence (2023)

**Alexey Kravatskiy**

## Original conjecture

Parisse, [Conjecture 1, Eq. (100), p. 81](https://crocodays.grad.hr/proc_ccd4/Parisse.pdf#page=27), proceedings of CroCoDays 2022, published June 2023, considers
$$f(1)=\zeta,\quad f(2n)=\alpha f(n),\quad f(2n+1)=\gamma f(n)+\delta f(n+1)\quad(n\ge1)$$
with integer parameters, $\alpha\ne0$, and intends $\delta\ne0$. For $a_0>\cdots>a_\ell\ge0$, let $N_i=\sum_{j=0}^i2^{a_j}$, $F_i=f(N_i)$, $t=\delta/\alpha$, $g=\gamma/\alpha$ and $d_i=a_{i-1}-a_i$. Define $S_d(t)=\sum_{k=0}^{d-1}t^k$ for $d\ge1$ and $S_0(t)=0$. The source's Eq. (100) states
$$F_0=\zeta\alpha^{a_0},\quad F_1=(\alpha t^{d_1}+gS_{d_1}(t))F_0,$$
$$F_i=(t^{d_i}+gS_{d_i}(t))F_{i-1}+(\alpha-\delta-g)t^{d_i+d_{i-1}-1}F_{i-2}\qquad(i\ge2).$$

## Counterexample

For $\alpha=\gamma=\zeta=1,\ \delta=2$ and exponents $(4,3,2,1)$, the partial sums are $16,24,28,30$ and the defining recurrence gives $F_0,F_1,F_2,F_3=1,3,5,7$, using $f(1)=f(2)=f(4)=f(8)=1$, $f(3)=3$, $f(7)=5$, $f(15)=7$ and the even-index rule. At $i=3$ the printed coefficients yield $3\cdot5-4\cdot3=3$, not $7$.

## Corrected scalar recurrence

Both initial values are valid, and for all $i\ge2$,
$$F_i=(t^{d_i-1}+gS_{d_i}(t))F_{i-1}-g t^{d_i-1}F_{i-2}.$$

Let $P_i=N_i/2^{a_i}$ and $G_i=\alpha^{a_i}f(P_i+1)$. Thus $F_i=\alpha^{a_i}f(P_i)$ and $G_0=\alpha F_0$. For integers $P\ge1,j\ge0$,
$$f(2^jP+1)=\delta^j f(P+1)+\gamma\sum_{k=0}^{j-1}\alpha^{j-1-k}\delta^k f(P),$$
by induction from the odd-index rule and $f(2^jP)=\alpha^j f(P)$; the sum is empty for $j=0$.

Since $P_i=2^{d_i}P_{i-1}+1$ and $P_i+1=2(2^{d_i-1}P_{i-1}+1)$, the identity gives
$$F_i=gS_{d_i}(t)F_{i-1}+t^{d_i}G_{i-1},\qquad
 G_i=gS_{d_i-1}(t)F_{i-1}+t^{d_i-1}G_{i-1}.$$
Subtracting $t$ times the second equation from the first gives $F_i-tG_i=gF_{i-1}$. At $i=1$ the first transition yields the claimed initial values. For $i\ge2$ replace $tG_{i-1}$ by $F_{i-1}-gF_{i-2}$ to prove the corrected recurrence. This proof divides only by the nonzero $\alpha$, so includes $\delta=0$ with $0^0=1$ for exponent zero.

## Exact validity of the original displayed formula

The original recurrence is valid for all binary expansions if and only if
$$\zeta=0\quad\text{or}\quad \delta=\alpha\quad\text{or}\quad\delta=0\quad\text{or}\quad(\delta=1,\gamma=0)\quad\text{or}\quad(\alpha=1,\gamma+\delta=1).$$

Indeed let $D_i$ be the original minus corrected right-hand side evaluated at the true $F_i$. Then
$$D_i=t^{d_i-1}[(t-1)F_{i-1}+((\alpha-\delta-g)t^{d_{i-1}}+g)F_{i-2}].$$
Substitution of the initial values yields $D_2=0$ for every choice; use $(t-1)S_d(t)=t^d-1$. Substitution of the corrected recurrence at $i-1$ gives for $i\ge3$
$$D_i=(t-1)t^{d_i+d_{i-1}-2}[(1-\delta)F_{i-2}-gF_{i-3}].$$
All exponents are nonnegative. The listed classes suffice: zero sequence, $t=1$, $t=0$ (both coefficients reduce to $F_i=gF_{i-1}$), vanishing bracket when $\delta=1,\gamma=0$, or the constant sequence $f(n)=\zeta$ when $\alpha=1,\gamma+\delta=1$.

Conversely, if $\zeta\ne0$, $t\notin\{0,1\}$, set $i=3,d_2=d_3=1$. Validity requires $(1-\delta)F_1/F_0=g$ for every $d_1\ge1$. With $d_1=1$, $F_1/F_0=\delta+g$, yielding $g=1-\delta$ since $\delta\ne0$. If $\delta=1$, this means $\gamma=0$. Otherwise $g\ne0$, and $d_1=2$ gives $F_1/F_0=\delta t+g(1+t)=g+t$, hence $g+t=1$. Consequently $t=\delta$ and $\alpha=1$, $\gamma=1-\delta$. This proves necessity.

## Related Work

The source's Theorem 3 already supplies a general binary matrix-product representation, and Theorem 4 proves three special triples with $\delta=\alpha$ (so $t=1$). The corrected formula is the more specific successive-one-gap scalar recurrence. Mansour's [2015 q-Stern continued fractions](https://doi.org/10.4064/ba63-1-2) cover a $\delta=1$ subfamily; [Spiegelhofer's 2014 dissertation, pp. 75–76](https://dmg.tuwien.ac.at/drmota/Thesis_Spiegelhofer.pdf#page=80) derives a run-based continuant for $\alpha=1$, and [arXiv:1610.00108](https://arxiv.org/abs/1610.00108) uses those transfer matrices for digit reversal. The present note corrects the expressly posed three-parameter scalar formula and characterizes its exact validity; it does not claim novelty for the matrix method or these earlier subfamilies.

## AI Usage
An OpenAI research agent derived the counterexample and corrected scalar recurrence.

## AI Reviewers
An independent OpenAI Dot agent checked the proof, historical source and related literature, and derived the full validity classification. No Lean formalization is claimed.
