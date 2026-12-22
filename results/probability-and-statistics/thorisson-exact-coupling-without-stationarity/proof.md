# Original question

In the presence of a stationary distribution, Thorisson proved that successful epsilon-couplings imply a successful exact coupling for the piecewise constant Markov processes in Chapter 6, Section 7.2. He then asked:

> “We leave open the question whether this holds without the assumption that there exists a stationary distribution.” *[Thorisson, Chapter 6, p. 214](https://interacting.math.cnrs.fr/HT_book-1-7.pdf#page=214) (Thorisson 2000)*

An exact coupling compares futures from the same clock; an epsilon-coupling allows clocks differing by at most $\epsilon$. In the distributional definitions of (Thorisson 2000), agreement is in law.

# Uniform removal of time averaging

Use the jointly measurable semigroup $P_t$ and common shift-measurable path space of (Thorisson 2000, chap. 6, Theorem 6.1). Let $\mu,\nu$ be initial laws. Write total variation distance as $d(\alpha,\beta)=\sup_A|\alpha(A)-\beta(A)|$, and set $A_h=h^{-1}\int_0^h P_s\,ds$. Define $$D=\lim_{t\to\infty}d(\mu P_t,\nu P_t),\qquad
 D_h=\lim_{t\to\infty}d(\mu A_h P_t,\nu A_hP_t).$$ The limits exist by contraction. Since $P_t A_h=A_h P_t$, contraction after $P_t$ gives $D_h\le D$. Contraction before $P_t$ gives, uniformly in $t$, $$d(\mu P_t,\mu A_hP_t)\le d(\mu,\mu A_h)
 \le h^{-1}\int_0^h d(\mu,\mu P_s)\,ds,$$ and the same bound holds for $\nu$. Consequently $$0\le D-D_h\le \omega(h):=
 \frac1h\int_0^h [d(\mu,\mu P_s)+d(\nu,\nu P_s)]\,ds.
 \tag{1}$$ For a process started in $\mu$, $d(\mu,\mu P_s)\le \mathbb P_\mu(X_s\ne X_0)$, and a right-continuous path with finitely many jumps on bounded intervals stays at its initial state for a positive random time. Thus $\omega(h)\to0$ as $h\downarrow0$.



**Theorem 1**. *Under the hypotheses of Thorisson’s Chapter 6, Section 7.2, apart from stationarity, successful distributional epsilon-couplings for all initial laws and all tolerances imply successful distributional exact couplings for all initial laws. In the usual Polish right-continuous setting the exact couplings can be taken pathwise.*





*Proof.* Thorisson’s Chapter 6, Theorem 6.1(a)–(b) gives convergence of the averaged future-path laws in total variation, so projecting them to their time-zero states gives $D_h=0$ for each $h>0$. Equation (1) gives $D=0$. State and future-path total variation agree by the Markov kernel and time-zero projection. Chapter 6, Theorem 4.1, or Chapter 4, Theorem 9.4, gives successful distributional exact coupling. The regular conditional law hypothesis of the latter yields pathwise coupling for Polish right-continuous processes. ◻



# A pairwise bound

Let $p$ be the success probability of a pathwise epsilon-coupling, with clocks $T,T'$ on success. Use offsets $U$ uniform on $[0,h)$ and $U'=(U+T'-T)\bmod h$ on success, otherwise $U'=U$. Both offsets are conditionally uniform. On success with $t\ge\max(T,T')$, the states at $t+U$ and $t+U'$ coincide except when the offset wraps, with conditional probability at most $\epsilon/h$. Thus $D_h\le1-p+\epsilon/h$ as $t\to\infty$.

Thorisson’s Chapter 4, Theorem 6.1(b), at integer times, gives exact pathwise success $1-D$ under regular conditional laws. By (1) this is at least $p-\epsilon/h-\omega(h)$. For exit rate $q$ with $M=\int q\,d(\mu+\nu)<\infty$, the first holding-time bound gives $\omega(h)\le Mh/2$, and the loss is at most $\sqrt{2M\epsilon}$ after optimizing $h$ (or letting $h\to\infty$ if $M=0$). Qualitative success needs no rate integrability.

# Related Work

Thorisson introduced the smooth total-variation criterion and epsilon-coupling inequality in (Thorisson 1994b), with further context in (Thorisson 1994a). Our step is the semigroup estimate (1). Searches including 2025–2026 found no explicit earlier answer.

# AI Usage

OpenAI Dot derived the uniform averaging and clock-offset bounds.

# AI Reviewers

An independent OpenAI reviewer checked the bounds and the distinction between distributional and pathwise coupling.





Thorisson, Hermann. 1994a. “Coupling and Convergence of Random Elements, Processes, and Regenerative Processes.” *Acta Applicandae Mathematicae* 34 (1–2): 85–107. <https://doi.org/10.1007/BF00994259>.





———. 1994b. “Shift-Coupling in Continuous Time.” *Probability Theory and Related Fields* 99 (4): 477–83. <https://doi.org/10.1007/BF01206228>.





———. 2000. *Coupling, Stationarity, and Regeneration*. Springer. <https://doi.org/10.1007/978-1-4612-1236-2>.




