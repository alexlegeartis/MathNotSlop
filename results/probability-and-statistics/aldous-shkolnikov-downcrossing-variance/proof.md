# Original question

A feasible contest consists of finitely or countably many continuous martingales $M_i\in[0,1]$ whose sum is one and which reach a unit vector at an almost surely finite time. Write $D_{ab}$ for the total number of completed passages from $b$ to $a$, with a new passage beginning only at a new hit of $b$ after the previous hit of $a$. In a $0$-feasible contest, the maximal probability tends to zero at the entrance, and labeling at any deterministic positive time yields a conditionally feasible contest (Aldous and Shkolnikov 2013, sec. 3.2). Aldous and Shkolnikov ask:

> For every $0$-feasible process, is $$\operatorname{Var}(D_{ab})\le
>   \left(\frac{1-b}{b-a}\right)^2+\frac{1-b}{b-a}\,?$$ *[Aldous and Shkolnikov, Conjecture 1 (2012)](https://arxiv.org/pdf/1211.2045#page=9); [journal Conjecture 5.2 (2013)](https://escholarship.org/content/qt1sb3d7dd/qt1sb3d7dd_noSplash_faa3bf5734e7cb1d13f6fe8e8e0139c6.pdf#page=12)*

Set $d=b-a$. An active interval $(S_i,R_i]$ for component $i$ begins at a hit of $b$ and ends at the next hit of $a$ or $1$, whichever occurs first. After an end at $a$, the component is inactive until its next hit of $b$. For a pair of components, each positive-duration intersection $(S,R]$ of their active intervals contributes $(M_i(S)-a)(M_j(S)-a)$. Let $C$ sum these contributions over all unordered pairs and all their overlaps.



**Theorem 1**. *For every $0$-feasible process, $$d^2\operatorname{Var}(D_{ab})
    =(1-b)(1-a)-2\mathbb E C .$$ In particular the conjectured bound is sharp. Equality holds exactly when no two active intervals overlap for positive duration, almost surely.*



# Quadratic covariation on active intervals

First start a feasible contest at a probability vector $p$ with $p_i\le b$. If $p_i=b$, its first activation is at time zero. Stop at fixation, and let $A$ be the winning index. For each component, the starts and ends of its active episodes are stopping times; every started interval ends by fixation. Continuity on the almost surely finite time interval implies only finitely many episodes for each component. The indicator $I_i$ of the union of its stochastic intervals $(S_i,R_i]$ is predictable. Put $G_i=\int I_i\,dM_i$, evaluated at fixation. Boundedness gives $\mathbb E\langle M_i\rangle_\infty
\le1$, so this is a centered square-integrable integral.

If $D_i$ counts the completed passages of $i$, the endpoints of its episodes give $$G_i=(1-b)\mathbf1_{\{A=i\}}-dD_i .$$ In particular, $\mathbb ED_i=(1-b)p_i/d$. With $D=\sum_i D_i$, this gives $\mathbb ED=(1-b)/d$ and almost sure finiteness of $D$. The number of started episodes of $i$ is $N_i=D_i+\mathbf1_{\{A=i\}}$. An episode starts at $b$ and ends at $a$ or $1$; the conditional mean of its endpoint is $b$, and hence its conditional mean squared displacement is $d(1-b)$. The isometry for martingale integrals and summation over episodes give $$\mathbb EG_i^2=d(1-b)\mathbb EN_i,\qquad
   \sum_i\mathbb EG_i^2=(1-b)(1-a).$$

Now fix two distinct components. For any two of their episodes, let $S$ be the later start and $R$ the earlier end. The event of a nonempty overlap, $S<R$ with $S<\infty$, is known at $S$. On that event both components are above $a$ at $S$, and one is at $a$ at $R$. In fact a component cannot reach $1$ while both are still active: the other must first pass through $a$ on its way to zero. Apply Itô’s product rule to $(M_i-a)(M_j-a)$ on that interval. Writing $B=\{S<R,\ S<\infty\}$, it yields $$\mathbb E\!\left[\mathbf1_B\int_{(S,R]}
            d\langle M_i,M_j\rangle\right]
    =-\mathbb E\!\left[\mathbf1_B
            (M_i(S)-a)(M_j(S)-a)\right].$$ The two stochastic integrals in the product rule have mean zero: their integrands, stopped on the overlap and set to zero off $B$, are bounded and predictable. For this fixed pair, the total variation of the covariation is bounded by $\langle M_i\rangle_\infty^{1/2}
 \langle M_j\rangle_\infty^{1/2}$ and is integrable. We may therefore sum over overlaps to get $\mathbb E(G_iG_j)=-\mathbb EC_{ij}\le0$, where $C_{ij}$ is the pair’s contribution to $C$.

Every finite subsum obeys $$\mathbb E\left(\sum_{i\in F}G_i\right)^2
                  \le\sum_{i\in F}\mathbb EG_i^2 .$$ Thus the countable sum converges in $L^2$ by its summable diagonal bound. Its terminal value is $1-b-dD$ by the endpoint formula. Expanding the second moment of finite sums and using monotone convergence for the nonnegative $C_{ij}$ gives the claimed identity at $p$. Every overlap contributes a strictly positive product, so the vanishing of the deficit is exactly the stated equality criterion.

# Entrance and sharpness

For a $0$-feasible process, let $E_t=\{\sup_{0<s\le t,i}M_i(s)<b\}$ at deterministic $t>0$. On $E_t$ no active interval has yet begun. Conditional on the history through $t$, the ranked labeling at $t$ satisfies the feasible law in the definition. Both $D$ and $C$ are unchanged by this labeling. With $m_0=(1-b)/d$, the preceding proof on this event gives $$\begin{split}
 \mathbb E[\mathbf1_{E_t}D]&=m_0\Pr(E_t),\\
 d^2\mathbb E[\mathbf1_{E_t}(D-m_0)^2]
       +2\mathbb E[\mathbf1_{E_t}C]
      &=(1-b)(1-a)\Pr(E_t).
 \end{split}$$ The events increase to a probability-one event as $t\downarrow0$. Monotone convergence on each nonnegative term proves the result, without requiring a martingale label at time zero.

For attainment, the original Proposition 5.1 gives a $0$-feasible process in which $D+1$ has the geometric distribution on $\{1,2,\ldots\}$ with parameter $d/(1-a)$. Its variance is $(1-b)(1-a)/d^2$. The equality criterion also forces this law: with no overlaps, at each activation the conditional probability of fixation before the active component hits $a$ is $d/(1-a)$. Otherwise exactly one downcrossing completes, and there is a next activation before fixation.

# Related Work

Aldous and Shkolnikov (Aldous and Shkolnikov 2013, sec. 5) introduced the active intervals, computed the mean downcrossing count, and constructed the geometric example. Their Proposition 5.3 established an upper bound asymptotically sharp as $a\uparrow b$. The identity above supplies the exact bound at every pair of thresholds; the other distributional questions in their paper are not addressed here.

# AI Usage

OpenAI Dot introduced the shifted-product argument on overlaps of active intervals, derived the exact variance identity, and worked out the countable and entrance limits.

# AI Reviewers

An independent OpenAI reviewer checked the original conjecture, the predictable interval construction and stopped product rule, and the countable and entrance arguments. The proof is analytic and uses no computational certificate.





Aldous, David, and Mykhaylo Shkolnikov. 2013. “Fluctuations of Martingales and Winning Probabilities of Game Contestants.” *Electronic Journal of Probability* 18 (47): 1–17. <https://doi.org/10.1214/EJP.v18-2422>.




