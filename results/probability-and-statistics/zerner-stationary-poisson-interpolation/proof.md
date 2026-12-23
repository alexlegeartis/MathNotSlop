# Original question

For a countably infinite $X\subset[0,1]$, let $Y_x$, $x\in X$, be independent homogeneous Poisson processes on $\mathbb R$ of intensities $\lambda_x>0$. An interpolant is a continuous $f:[0,1]\to\mathbb R$ with $f(x)\in Y_x$ at each $x\in X$. Zerner asks when there is a simple point process of infinitely many such functions, with distinct values in each column and with a law invariant under translating all function values by the same real number. The first preprint summarizes the question as asking when one can

> “match infinite subsets of infinitely many Poisson point processes in a continuous and stationary way” *Zerner, Open Problem 7, [p. 18](https://arxiv.org/pdf/1007.5327v1#page=18) (Zerner 2010)*

It is Open Problem 6 in the [published version](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/895/895-3045-1-PB.pdf#page=18), p. 998 (Zerner 2011).

# Criterion



**Theorem 1**. *The requested family exists if and only if $$\label{crit}
 \sum_{x\in X}e^{-\varepsilon\lambda_x}<\infty
 \qquad\text{for every }\varepsilon>0.$$ When <a href="#crit" data-reference-type="eqref" data-reference="crit">[crit]</a> holds, the family can be constructed measurably and equivariantly under vertical translations of the given columns, without additional randomness.*



#### Necessity.

Zerner’s Theorems 1 and 4 show that <a href="#crit" data-reference-type="eqref" data-reference="crit">[crit]</a> is necessary even for one continuous interpolant. A function on $[0,1]$ extends by constants to all of $\mathbb R$, so the theorem applies to this domain without any extra condition.

#### Isolated anchors and deterministic blocks.

Fix $x_0\in X$, list the other columns as $x_1,x_2,\ldots$, and take as anchors the points $y\in Y_{x_0}$ with no other point of that column within distance $3$. Their slabs $[y-1,y+1]$ are disjoint. There are almost surely infinitely many anchors in each direction: in disjoint length-ten intervals, the independent events that there is exactly one point in the middle two units and none elsewhere in the interval each have the same positive probability. Every such point is an anchor.

Set $e_j=2^{-j-4}$ for $j\ge1$. Choose deterministic increasing integers $N_0,N_1,\ldots$ so that $$\label{tails}
 \sum_{i>N_{j-1}}\exp(-2e_j\lambda_{x_i})<2^{-j-2}
 \qquad(j\ge1).$$ This is possible by <a href="#crit" data-reference-type="eqref" data-reference="crit">[crit]</a>. In an anchor’s slab, start by requiring a point within $1/8$ of $y$ in each of the first $N_0$ columns. This finite event has positive probability. Choose the nearest such point, taking the lower one in a tie. Give the knots $-1,x_0,2$ height $y$, add the chosen knots, and interpolate linearly on $[-1,2]$ to obtain $F_0$.

#### Construction in one slab.

In block $j$, require for each $N_{j-1}<i\le N_j$ a point of $Y_{x_i}$ within $e_j$ of $F_{j-1}(x_i)$. Incorporate the nearest such point at each new knot and leave all old knots unchanged. Let $F_j$ be the resulting piecewise linear interpolation. The difference is at most $e_j$ in supremum norm, since this holds at every knot of the common subdivision. Thus all queried windows stay inside the slab, by $$\|F_j-y\|_\infty\le 1/8+\sum_{h=1}^j e_h<1/4 .$$ This construction does not require the horizontal knots to be uniformly separated. If all blocks succeed, the uniform limit is continuous, retains every assigned value, and restricts to the desired interpolant on $[0,1]$.

Conditional on the anchor column and all information from earlier blocks in this slab, the new windows have length $2e_j$, their centers are already fixed, and their columns are independent and unread. The Poisson void probabilities and <a href="#tails" data-reference-type="eqref" data-reference="tails">[tails]</a> bound the conditional chance of block failure by $2^{-j-2}$. The finite initialization probability times $\prod_{j\ge1}(1-2^{-j-2})$ is therefore a positive uniform lower bound on slab success.

#### The point process.

After conditioning on $Y_{x_0}$, all slab positions are fixed. The other columns have independent restrictions in the disjoint slabs, so the success events are conditionally independent. Almost surely infinitely many slabs in each direction succeed. Any two output functions have distinct values in every column, since they stay inside disjoint slabs.

Nearest-point selection is measurable on the finite restricted configurations and the finite interpolations are measurable continuous-function-valued maps. Success is a countable intersection of measurable events, and the uniform limit on success is measurable. Summing one point mass for each successful anchor therefore defines a random counting measure on $C([0,1])$. It is simple and finite on bounded sets: bounded evaluation at $x_0$ limits the contributing anchors to a bounded interval of $Y_{x_0}$. Each operation commutes with simultaneous vertical translation, including the lower tie rule, so the counting measure has the required stationary law. The length-ten intervals were used only to prove that anchors exist; the actual selection rule has no fixed grid.

# Related Work

Zerner (Zerner 2011, Theorem 4) constructs one interpolant using successive small changes of a polygonal function. We use that idea in independent disjoint slabs, with deterministic intensity blocks and prescribed heights in a common anchor column. The isolated anchor selection gives a translation-equivariant family without externally supplied randomness. Holroyd, Pemantle, Peres and Schramm (Holroyd et al. 2009) study Poisson matching, cited in the original question as a motivation. Their two-color matching does not impose interpolation across countably many columns. Our result is for continuous functions; it does not assert the same criterion for stronger regularity classes.

# AI Usage

OpenAI Dot developed the isolated-anchor slab construction and its conditional Poisson bounds, checked the exact question across both versions, and drafted the proof.

# AI Reviewers

A separate OpenAI research agent checked the original continuous scope, the deterministic blocks, conditional independence, uniform convergence, and stationarity and measurability of the function-space point process.





Holroyd, Alexander E., Robin Pemantle, Yuval Peres, and Oded Schramm. 2009. “Poisson Matching.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 45: 266–87. <https://arxiv.org/abs/0712.1867>.





Zerner, Martin P. W. 2010. “Interpolation Percolation.” <https://arxiv.org/pdf/1007.5327v1#page=18>.





———. 2011. “Interpolation Percolation.” *Electronic Journal of Probability* 16: 981–1000. <https://doi.org/10.1214/EJP.v16-895>.




