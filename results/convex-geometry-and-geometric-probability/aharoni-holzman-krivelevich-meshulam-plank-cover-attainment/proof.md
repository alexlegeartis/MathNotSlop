# The question

For $S\subseteq[0,1]^n$, write $$\tau(S)=\inf\left\{\sum_{j=1}^n |I_j|:\;
 I_j\subseteq[0,1]\ \text{Lebesgue measurable},\ 
 \forall x\in S\ \exists j\ (x_j\in I_j)\right\}.$$ Here $|I_j|$ is Lebesgue measure. Aharoni et al. [@ahkm2002 p. 587] conjectured that the infimum is a minimum for every measurable $S$. Their fractional covering number $\tau^*(S)$ uses nonnegative measurable functions $f_j$ with $\sum_jf_j(x_j)\geq1$ on $S$, and minimizes $\sum_j\int_0^1f_j$. We settle the integral-attainment question, not the different packed-convex plank conjectures in the paper.

::: theorem
For $n=2$ every subset of the unit square has a measurable coordinate cover of width $\tau(S)$. For every $n\geq3$ there is a compact path-connected finite union of segments in the unit cube with $\tau(S)=\tau^*(S)=1/2$, but no integral cover attains that width.
:::

# A rotation obstruction in three coordinates

Let $\ell=1/6$ and parametrize three disjoint half-open intervals in each coordinate $j\in\{A,B,C\}$, with $0\leq x<1$, by $$j_0(x)=\ell x,\qquad j_1(x)=\ell+\ell x,\qquad j_D(x)=2\ell+4\ell x.$$ Let $T(x)=x+\alpha\pmod 1$ for irrational $\alpha$. At every $x$ include six triples, one for each edge of the cyclically ordered vertices $$A_0,\ B_1,\ C_0,\ A_1,\ B_0,\ C_1.$$ For an edge use its two displayed coordinate values at $x$, and put the missing coordinate at its dummy value $j_D(x)$. Include also the two triples $$(A_0(x),B_0(Tx),C_D(x)),\qquad
 (A_1(x),B_1(Tx),C_D(x)).$$ Call their union $S_0$. The six baseline triples are straight parametrized segments, and each of the two other graphs is piecewise affine with two pieces. Hence $S=\overline{S_0}$ is a finite union of ten closed segments, differing from $S_0$ by finitely many points. Such added points can be covered by adding finitely many coordinate values at zero cost.

For any measurable coordinate cover, count the tags whose values are selected at fibre $x$. The total width is $$\ell\int_0^1 (\#\text{real tags selected}+4\#\text{dummy tags selected})\,dx.$$ For every $x$, the integrand is at least $3$: a dummy costs $4$, and without dummies the six baseline constraints are exactly the edges of an even cycle, whose minimum vertex cover has three vertices. Equality occurs only for the two alternating covers, namely all three real tags of index $0$ or all three of index $1$. Indeed each of six edges must then have exactly one of its endpoints selected.

Thus $\tau(S)\geq1/2$. Equality would imply that for almost every $x$ the chosen tags are exactly one alternating cover, specified by a measurable bit $c(x)$. On the conull set where this holds at $x$ and $Tx$, the two cross triples force $c(Tx)=1-c(x)$, since equality of the bits leaves the other cross triple uncovered. Consequently $c(T^2x)=c(x)$ almost everywhere. The irrational rotation $T^2$ is ergodic, so this measurable bit must be constant almost everywhere, contradicting alternation. No cover of width $1/2$ exists.

On the other hand, choose integers $k$ with $\{k\alpha\}\to 1/2$ and put $c_k(x)=\lfloor2\{kx\}\rfloor$. Select the three real tags of index $c_k(x)$ on each fibre and also $C_D(x)$ if $c_k(Tx)=c_k(x)$. Baseline and cross constraints all hold. As $\{kx\}$ is uniform under Lebesgue measure, the bad set has measure $2|\{k\alpha\}-1/2|\to0$. These covers have widths $1/2+4\ell|\{c_k\circ T=c_k\}|\to1/2$. Hence $\tau(S)=1/2$.

For the fractional cover, use weight $1/2$ on each real interval and zero on the dummy intervals, resetting finitely many endpoint values to one. It has width $1/2$. Conversely, summing all six baseline fractional constraints counts each real and each dummy tag twice, so the fibre sum of all tags is at least $3$; the weighted cost is at least that sum. Thus $\tau^*(S)=1/2$ as well.

# Higher dimension and connectedness

For $n>3$, augment every parametrized triple by the coordinate $x$ in each new coordinate. The extra tag in the width integral has weight $1=6\ell$. This preserves the pointwise lower bound and its equality condition: selecting even one extra tag costs more than $3\ell$. The same irrational-rotation contradiction applies, and the covers approaching the infimum may ignore the extra coordinates. The closure remains a finite union of segments, and the endpoint correction costs zero. For the fractional lower bound in this extension, summing the six baseline constraints counts each extra tag six times; after dividing by two the resulting lower bound is $3$ for the sum of real and dummy tags plus three times the sum of extra tags, which is no larger than the weighted fibre cost. The fractional construction ignores the extra coordinates.

Finally, finitely many axis-parallel segments within the cube can connect the finitely many components. Each added segment has a constant coordinate, and selecting that coordinate's fixed value covers it at zero cost. Adding these connectors leaves both infima and the contradiction unchanged, giving the stated compact path-connected example in every dimension at least three.

# Attainment in the square

For the original class of measurable sets, this assertion already follows from the fractional attainment stated in [@ahkm2002 p. 586] and their threshold-rounding proof of Theorem 3.1 (p. 589): when $n=2$, the simplex thresholds are $t,1-t$, so an optimal fractional cover gives an integral cover of no greater width. Kellerer [@kellerer1984 Proposition 3.5, p. 425] explicitly proved attainment for Borel sets in two coordinates by the same rounding. We include the direct compactness argument, which also applies to an arbitrary subset of the square.

Let a sequence of measurable integral covers have widths converging to $\tau(S)$. Their indicators lie in the unit ball of $L^2[0,1]\oplus L^2[0,1]$, up to a constant. Extract a weakly convergent subsequence. By Mazur's lemma convex combinations of tails converge strongly to a pair $(f_1,f_2)$, and a further subsequence converges almost everywhere in each coordinate. Reset both limits to one on their respective exceptional null sets. At every pair in $S$, either an exceptional coordinate is reset, or pointwise convergence and the inequality for each convex combination give $f_1(x_1)+f_2(x_2)\geq1$. Also $0\leq f_j\leq1$ and the sum of the integrals is $\tau(S)$.

For $t\in[0,1]$ define $I_1(t)=\{f_1\geq t\}$ and $I_2(t)=\{f_2\geq1-t\}$. Every such pair covers $S$, and averaging their widths over uniform $t$ gives $\int f_1+\int f_2=\tau(S)$. Since each width is at least $\tau(S)$, almost every $t$ attains it. This proves the positive assertion. In dimension one, for measurable $S$, the set itself is a minimum.

# Scope and prior work {#scope-and-prior-work .unnumbered}

Fractional attainment and the planar case of the original question follow from the earlier results just described, and are not new here. Kellerer’s Example 3.4 [@kellerer1984 p. 425] gives a finite three-coordinate gap between integral and fractional covering costs, not failure to attain the integral infimum. Côté and Wang [@cotewang2026 Proposition 6] give the corresponding two-coordinate cover-value identity for closed sets in their study of upper copula capacities. Infinite hypergraph fractional matching and covering optima in a different cardinal/summed setting were treated in [@ah1992]. The impossibility of measurable two-coloring of the irrational-rotation graph, together with the existence of arbitrarily close measurable two-colorings, is classical; see Pikhurko [@pikhurko2021 Example 1.1 and §9]. The contribution here is the weighted six-cycle encoding of that obstruction into the coordinate-plank problem in dimension three, with the connected compact extension to every higher dimension and equal fractional and integral infima. The result concerns measurable coordinate sets as defined in the original paper, not single interval planks, and does not address its packed-convex conjectures.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the weighted cycle and rotation construction, the square attainment proof, and the original-source and priority comparison.

# AI Reviewers {#ai-reviewers .unnumbered}

An independent OpenAI reviewer checked the original statement and the dimension classification, including the weight gap, approximation, connected extension, fractional equality, and threshold rounding. A subsequent independent review on 30 December 2026 rechecked the mathematics and the earlier planar and measurable-coloring results.
