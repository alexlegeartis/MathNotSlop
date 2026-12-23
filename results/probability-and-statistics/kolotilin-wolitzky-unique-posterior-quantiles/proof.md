# Cut masses and support

Fix a prior law $F$ on a compact real interval and a level $0<q<1$. An experiment is a random posterior probability measure $G$ with $\mathbb E G=F$. A point $y$ is a $q$-quantile if $G((-\infty,y))\le q\le G((-\infty,y])$. Write $\mathcal H^\star$ for the laws of $y$ induced by experiments in which the quantile is unique almost surely. Kolotilin and Wolitzky (Kolotilin and Wolitzky 2024, 1403, footnote 6) wrote:

> *A complete characterization of the set $\mathcal H^\star$ remains an open problem.*

Here uniqueness concerns the quantile of each posterior, not the experiment that implements its law.



**Theorem 1**. *A law $H$ belongs to $\mathcal H^\star$ if and only if all three conditions hold.*

1.  *For every $t$ and each $I=(-\infty,t)$ or $(-\infty,t]$, one has $F(I)\ge q H(I)$, strictly if $H((-\infty,t))>0$.*

2.  *For every $t$ and each $I=(t,\infty)$ or $[t,\infty)$, one has $F(I)\ge (1-q)H(I)$, strictly if $H((t,\infty))>0$.*

3.  *For $H$-almost every $y$ and every $\delta>0$, $$F((y-\delta,y])>0,\qquad F([y,y+\delta))>0 .$$*



Neither the exceptions to strictness nor the support condition can be discarded. For a uniform prior on $[0,1]$ and $q=1/2$, revealing which half contains the state gives $H=(\delta_{1/4}+\delta_{3/4})/2$, saturating the lower closed cut at $1/4$. Conversely, for $F=(\delta_0+\delta_1)/2$ and $H=(1-s)F+s\delta_{1/2}$ with $0<s<1$, both cut conditions hold, but no posterior can have a unique median at $1/2$. For atomless priors with full interval support the support test is automatic under the weak inequalities: they exclude target atoms at the interval endpoints.

# Why the tests are necessary

Given a posterior with quantile $y$, split its law into $qL+(1-q)U$, where $L$ is supported on $(-\infty,y]$ and $U$ on $[y,\infty)$, dividing an atom at $y$ as needed. Its quantile is unique precisely when $$\label{eq:touch}
 \sup\operatorname{supp}L=y=\inf\operatorname{supp}U .$$ Indeed, for each $x<y$ the lower part must leave positive mass above $x$; the reflected requirement applies to the upper part. Thus for $y<t$ the posterior mass on *either* lower half-line at $t$ is strictly greater than $q$. On the closed lower half-line it is at least $q$ also for $y=t$. Integration proves both lower tests, and reflection proves the upper ones.

Almost surely the posterior is supported on $S=\operatorname{supp}F$, by a countable open basis. A unique quantile must lie in $S$. A point of $S$ violating the bilateral condition must be an endpoint of a gap (including the two exterior gaps) where $F$ has no atom. These points are countable, so almost surely the posterior has no atom at any of them. The gap then makes <a href="#eq:touch" data-reference-type="eqref" data-reference="eq:touch">[eq:touch]</a> impossible at that endpoint.

# Completing local plans

Call a joint prescription of a target $y$ and conditional lower and upper parts on its two sides a weak plan if its unconditional target and state laws are $H,F$, respectively, without requiring <a href="#eq:touch" data-reference-type="eqref" data-reference="eq:touch">[eq:touch]</a>. We use the weak matching theorem of (Kolotilin and Wolitzky 2024): the non-strict cut conditions alone suffice. Indeed, for $s$ uniform on $(0,1)$ they give $$F^{-1}(qs)\le H^{-1}(s)\le F^{-1}(q+(1-q)s)$$ almost surely. Use the middle point as $y$, with lower and upper masses $q$ and $1-q$ at the outer points, and condition on $y$. Normalization gives the same completion for finite positive measures of equal mass.

Let $D(t)=F((-\infty,t])-qH((-\infty,t])$ and $E(t)=F((t,\infty))-(1-q)H((t,\infty))$. Their left limits give the other half-line conventions. If $H((-\infty,a))>0$, then $$\inf_{t\ge a}D(t)>0 .$$ Both one-sided values are positive on the compact portion of this half-line by the strict tests. A sequence with values tending to zero would have a monotone subsequence contradicting one of those values. Past the state interval $D=1-q$. Similarly $H((b,\infty))>0$ implies $\inf_{t\le b}E(t)>0$.

#### Pinning the nonatomic target mass.

Except for an $H$-null set and the target atoms, the points $y$ are interior to the convex hull of $\operatorname{supp}H$, are not prior atoms, and have prior mass strictly to each side in every neighborhood. For each such $y$ and each $k$ choose rational open intervals $I<B<J$ of total span $<1/k$, with $y\in B$, $F(I)F(J)>0$, and positive $H$-mass strictly on both sides of their hull. There are countably many triples. Ignore those with $H(B)=0$. For each of the others reserve a subplan of total mass $\varepsilon>0$: draw $y$ from $H$ restricted and normalized on $B$, and its lower and upper parts independently of $y$ from $F$ restricted and normalized on $I$ and $J$ respectively.

For small $\varepsilon$ the residual marginals are positive measures. The amount subtracted from $D(t)$ vanishes to the left of the hull and is at most $\varepsilon$ elsewhere, where the original $D$ has a positive infimum. The reflected argument works for $E$. Hence the remaining cut inequalities hold, and a weak plan completes the prescription. For almost every $y$ in $B$, each conditional part now puts positive mass within $1/k$ of $y$.

#### Pinning a target atom, including the extreme ones.

Fix an atom $y$ and a desired radius $\delta$. If any target mass lies below $y$, shrink $\delta$ until some lies below $y-\delta$. Do the same above $y$ if possible. If $F((y-\delta,y))>0$, take $L$ to be a normalized restriction of $F$ to a compact interval of positive mass strictly inside $(y-\delta,y)$. Otherwise take $L=\delta_y$, permitted by condition 3. Choose $U$ symmetrically. Reserve target mass $\varepsilon\delta_y$ and state mass $\varepsilon(qL+(1-q)U)$, choosing $\varepsilon$ small enough for domination by $H,F$.

For $t<y$, this subtracts $q\varepsilon L((-\infty,t])$ from $D(t)$. If $H$ has no mass below $y$, domination by $F$ already pays this cost; otherwise the cost vanishes below $y-\delta$ and $D$ has a positive infimum thereafter. For $t\ge y$ the cost is $(1-q)\varepsilon U((-\infty,t])$. If $U$ lies a positive distance to the right of $y$, it only costs slack at cuts uniformly separated from $y$, where $D$ has a positive infimum because $H\{y\}>0$. If $U=\delta_y$, there is no prior mass in $(y,y+\delta)$. At any interior point $t$ of that gap, $$F((-\infty,y])=F((-\infty,t])>qH((-\infty,t])\ge qH((-\infty,y]).$$ Thus $D(y)>0$; right continuity protects a right neighborhood of $y$ and the infimum bound protects the remaining cuts. We have checked $D$ for small $\varepsilon$, and left limits give the open lower rays too. Reflecting the entire argument with level $1-q$ checks both upper rays. Weak completion is therefore available, with positive mass on each side within the desired radius of this particular atom.

#### A single experiment.

Take a countable mixture, with all weights positive, of the complete plans just constructed for the rational triples and for the target atoms at each radius $1/k$. Each has identical target marginal $H$, so conditional on $y$ their mixture weights do not change. Outside one $H$-null set, the averaged lower and upper kernels put positive mass within every $1/k$ of $y$, and are supported on the correct sides. By <a href="#eq:touch" data-reference-type="eqref" data-reference="eq:touch">[eq:touch]</a>, conditioning on this $y$ gives a posterior with unique quantile $y$. The average posterior has prior $F$. This proves Theorem <a href="#th:main" data-reference-type="ref" data-reference="th:main">1</a>.

# Related Work

Benoît and Dubra (Benoît and Dubra 2011) gave finite-bin tests in the context of apparent overconfidence. Yang and Zentefis (Yang and Zentefis 2024, Theorems 2–3) characterized laws with tie-breaking and gave uniformly tightened sufficient conditions for unique quantiles when the prior has full interval support. Kolotilin and Wolitzky (Kolotilin and Wolitzky 2024, Theorem 1) provided the weak matching construction used here and a density theorem under a positive prior density. Theorem <a href="#th:main" data-reference-type="ref" data-reference="th:main">1</a> determines the exact set, including attainable boundary laws and priors with gaps.

# AI Usage

OpenAI Dot developed the local reservation and countable-mixture proof, worked out the extreme-atom cases, and checked the original question and the earlier finite-bin and weak-matching results.

# AI Reviewers

A separate OpenAI Dot review checked both conventions at each cut, the subtraction and completion of subplans, endpoint atoms, and the disintegration step giving a single uniquely implementing experiment. No formal verification is claimed.





Benoît, Jean-Pierre, and Juan Dubra. 2011. “Apparent Overconfidence.” *Econometrica* 79 (5). <https://doi.org/10.3982/ECTA8583>.





Kolotilin, Anton, and Alexander Wolitzky. 2024. “Distributions of Posterior Quantiles via Matching.” *Theoretical Economics* 19: 1399–1413. <https://doi.org/10.3982/TE6057>.





Yang, Kai Hao, and Alexander K. Zentefis. 2024. “Monotone Function Intervals: Theory and Applications.” *American Economic Review* 114 (8): 2239–70. <https://doi.org/10.1257/aer.20230330>.




