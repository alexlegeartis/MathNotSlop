# The question

For a bounded measurable set $A\subset\mathbb R^d$ of positive measure, let $\mu_A$ denote normalized Lebesgue measure on $A$. For sets with barycenter zero, the reduced designator of Fischer and Slodkowski [@fischer2001 §5, p. 503] is $$\widetilde\Psi_A(g)=\int(g(x)-1)_+\,d\mu_A(x)
 \quad(g\in(\mathbb R^d)^*).$$ Their Theorem 5.5 shows that convex integral-mean majorization $A\prec B$ implies $\widetilde\Psi_A\le\widetilde\Psi_B$, and asks whether the converse holds for $d\ge2$; the equivalent hinge test appears earlier on p. 493. The order $A\prec B$ requires $\int F\,d\mu_A\le\int F\,d\mu_B$ for every continuous convex $F$ on the common convex hull.

::: theorem
**Theorem 1**. *For every $d\ge2$ there are nested compact sets $A\subset B'$ of positive volume, each a finite union of closed balls with barycenter zero, satisfying $$\int(g(x)-t)_+\,d\mu_A
 \le\int(g(x)-t)_+\,d\mu_{B'}
 \quad\text{for every linear }g\text{ and }t\in\mathbb R,$$ but $A\not\prec B'$.*
:::

::: proof
*Proof.* Take a regular $d$-simplex centered at the origin with inradius one. Its $N=d+1$ vertices $v_i$ have norm $d$, and the facet centers are $a_i=-v_i/d$. Consider two centered discrete probability distributions $X$ uniform on the $a_i$ and $Y$ which is uniform on the $v_i$ with total probability $1/d$, and zero with remaining probability $1-1/d$.

For a linear $g$ put $q_i=g(v_i)$, so $\sum_iq_i=0$. For $t\ge0$, let $J=\{i:-q_i>dt\}$. If $J$ is empty the desired inequality is immediate. Otherwise, writing $S=\sum_{q_i>0}q_i$, we have $$d\sum_i(-q_i/d-t)_+
 =\sum_{i\in J}(-q_i-dt)
 \le S-d|J|t
 \le S-\#\{q_i>0\}t
 \le\sum_i(q_i-t)_+.$$ Here the number of positive $q_i$ is at most $d$ because $J$ contains a negative entry. Dividing by $dN$ gives the stop-loss inequality $\mathbb E(g(X)-t)_+\le\mathbb E(g(Y)-t)_+$. For $t<0$, write $(a-t)_+=(t-a)_++a-t$ and use the equal means and the already proved inequality with $-g,-t$. Since bounded scalar convex functions on the common projection interval can be uniformly approximated by affine combinations of hinges with nonnegative coefficients, every scalar convex-projection test follows.

Let $U_r$ be independent and uniform on the centered closed ball of radius $r$. Adding the same independent noise preserves the scalar convex order, by conditioning on the noise. Increase the radius in the central component of $Y+U_r$ to $$R=(N(d-1))^{1/d}r\ge r.$$ This step also preserves the projected inequalities: for any convex scalar test, the expectation under centered homothetic ball noise is nondecreasing with its scale, by convexity and the zero mean. For small enough $r$, all balls centered at $a_i,v_i,0$ are disjoint. Let $A$ be the union of the $N$ radius-$r$ balls at $a_i$, and let $B$ be the union of the $N$ radius-$r$ balls at $v_i$ together with the central ball of radius $R$. The volume fraction of the vertex balls in $B$ is $Nr^d/(Nr^d+R^d)=1/d$, so the normalized measures are exactly the smoothed distributions just described. Both barycenters are zero.

Let $F$ be the maximum of the $d+1$ linear forms corresponding to the outward unit normals of the simplex facets. This is convex and $1$-Lipschitz, equals $1$ at every $v_i,a_i$, and vanishes at zero. Therefore $$\int F\,d\mu_A\ge1-r,\qquad
 \int F\,d\mu_B\le\frac{1+r}{d}+
                  \left(1-\frac1d\right)R.$$ The first quantity is strictly greater than the second for sufficiently small $r$.

Finally put $B'=A\cup B$. Since $A$ and $B$ are disjoint, $\mu_{B'}$ is a fixed positive mixture of $\mu_A$ and $\mu_B$. The projected inequalities and strict reverse inequality for $F$ persist for this mixture. This proves the nested counterexample. ◻
:::

The distinction between one-dimensional projected convex order and multivariate convex order for general probability laws is classical; see [@koshevoy1995; @koshevoy1998]. The contribution here is the explicit realization with normalized Lebesgue measures of sets, even nested compact unions of balls, as required in the original question. In dimension one, scalar hinge representation yields the converse for bounded laws of the same mean, in agreement with the one-dimensional analysis in [@fischer2001].

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the simplex-mixture comparison and its realization by normalized volumes of balls.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the original reduced-designator question, projection inequalities, smoothing, and strict multivariate convex witness.
