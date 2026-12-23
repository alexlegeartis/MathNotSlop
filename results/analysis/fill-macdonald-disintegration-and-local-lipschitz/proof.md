# Two sampling questions

Let $X_1,\ldots,X_n$ be independent with law $\mu$ on a Polish space whose compatible metric $d$ need not be complete. Write $\mu_n=n^{-1}\sum_i\delta_{X_i}$. A radius $r$ works for *disintegration* if there are probability measures $\mu_i$ supported in the closed balls $B(X_i,r)$ and averaging to $\mu$. It works for *average-case approximation* if, simultaneously for all Lipschitz $f$, $$\label{eq:test}
 |\mu f-\mu_n f|\le \frac r n\sum_{i=1}^n\operatorname{Lip}(f|_{B(X_i,r)}).$$ The radius works asymptotically if there are $r_n\to0$, $\varepsilon_n\to0$ for which its successful event has probability at least $1-\varepsilon_n$. Conditioning a coupling on its empirical label shows that the least disintegration radius is $W_\infty(\mu,\mu_n)$; repeated sample values can be split equally among their labels. Integrating $f-f(X_i)$ against each $\mu_i$ then gives <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a>.

Fill and MacDonald’s Conjecture 6.2 asks whether the implication reverses asymptotically (Fill and MacDonald 2025, 19):

> *asymptotically average-case approximable if and only if $(X,d,\mu)$ is asymptotically disintegrable.*

Their Conjecture 6.1 on the same page predicts the disintegration radius $$O((\log n/n)^{1/\max(2,D)})$$ at polynomially small failure probabilities on every compact connected Riemannian manifold of dimension $D$, with density bounded above and away from zero.

# Exactly which supports work?

Let $K$ be the closure of $\operatorname{supp}\mu$ in the metric completion.



**Theorem 1**. *The two properties hold asymptotically if and only if $K$ is compact and connected. If $K$ is compact, connected and not a singleton, then for any given $0<\varepsilon_n\to0$ there are shrinking radii with failure probability at most $\varepsilon_n$ if and only if $\log(1/\varepsilon_n)=o(n)$. This characterization holds for either property. For a point mass there is no failure.*





*Proof.* On a successful sample for <a href="#eq:test" data-reference-type="eqref" data-reference="eq:test">[eq:test]</a>, the closed set $C=\bigcup_i B(X_i,r)$ covers $\operatorname{supp}\mu$: otherwise the bounded Lipschitz test $\min(1,d(\cdot,C))$ has positive integral but is identically zero on each sampled ball. Thus successes at shrinking radii give finite nets at arbitrarily small scales, and $K$ is compact.

If $K$ is disconnected, write it as the union of disjoint nonempty compact sets $K_0,K_1$ separated by $h>0$. Both have positive mass, say $p,1-p$. For $r<h/4$ take a Lipschitz cutoff equal to one for $d(\cdot,K_0)\le h/4$ and zero for $d(\cdot,K_0)\ge 3h/4$. It is constant throughout each sampled ball almost surely, so success requires that the number of draws in $K_0$ be exactly $np$. This binomial point probability is $O_p(n^{-1/2})$, or zero. Hence the success probability cannot approach one.

Conversely, fix $\delta>0$ and choose a finite maximal $\delta$-separated net in compact connected $K$. Its $k$ Borel Voronoi cells, with ties broken by index, each contain a relative open ball of radius $\delta/2$, so their least mass $m$ is positive. Each cell lies in the closed $\delta$-ball about its center. Join centers within $3\delta$; the graph is connected, since different graph components would give a disjoint closed cover of $K$ by their unions of $\delta$-balls. Hoeffding’s inequality gives failure probability at most $$2k\exp\{-2n(m/(2k))^2\}$$ for the event that the absolute discrepancy of every cell mass is at most $m/(2k)$. For any proper nonempty set $I$ of cells, the closed graph neighborhood $N[I]$ contains an additional cell. Therefore $\mu_n(I)\le\mu(I)+m/2\le\mu(N[I])$; for the full set the masses agree. Weighted Hall gives a coupling with mass traveling only within or between neighboring cells. Lift its entries using the conditional measures in the two cells, with the empirical side on its sample labels. Every move has length at most $5\delta$. This uses the completion only for the finite partition; the lifted marginals are the original laws.

For every fixed $\delta$, the displayed failure bound decays exponentially. If $\log(1/\varepsilon_n)=o(n)$, it is eventually at most $\varepsilon_n$ separately for each $\delta=1/j$; increasing $j$ sufficiently slowly gives the desired radii.

Finally a nontrivial connected $K$ is infinite. For any $\eta>0$ choose more than $1/\eta$ disjoint positive-mass open balls of common radius $2s$ about distinct support points. At least one such ball has mass $p<\eta$. As soon as $r_n<s$, missing this ball leaves its concentric $s$-ball uncovered, so the failure probability is at least $(1-p)^n$. Letting $\eta\downarrow0$ shows $\limsup n^{-1}\log(1/\varepsilon_n)=0$. ◻



# The critical dimension

On the flat torus $\mathbb T^2=(\mathbb R/\mathbb Z)^2$ with Haar law $\mu$, the coordinatewise fold $x\mapsto 2d_{\mathbb R/\mathbb Z}(x,0)$ gives a $2$-Lipschitz map onto the Euclidean square carrying $\mu$ to the uniform law $\lambda$. Its empirical image $\lambda_n$ is an independent uniform sample. Pushing forward couplings gives $W_\infty(\lambda,\lambda_n)\le 2W_\infty(\mu,\mu_n)$.

Take $n=k^2$ and let $G_n$ be the uniform measure on the grid of cell centers. Assigning each square cell to its center costs at most $\sqrt{2}/(2k)$. The distance $W_\infty(G_n,\lambda_n)$ is the least possible longest edge of a perfect matching, by Hall’s theorem. By the sharp planar matching bound of Leighton and Shor (Leighton and Shor 1989; García Trillos and Slepčev 2015), with probability tending to one $$2W_\infty(\mu,\mu_n)
 \ \ge\ W_\infty(G_n,\lambda_n)-\frac{\sqrt 2}{2k}
 \ \ge\ c\frac{(\log n)^{3/4}}{\sqrt n}-\frac{\sqrt 2}{2k}.$$ Thus no fixed constant times $\sqrt{\log n/n}$ suffices on this closed surface. This disproves Conjecture 6.1.

# Related Work

Jylhä and Rajala (Jylhä and Rajala 2016) showed that on a connected compact support, ordinary transportation convergence of measures supported there controls $W_\infty$ convergence. The finite-cell argument above additionally identifies which failure probabilities are attainable for the simultaneous local test. In Euclidean domains the optimal empirical upper bounds are due to García Trillos and Slepčev (García Trillos and Slepčev 2015); García Trillos, Gerlach, Hein and Slepčev (García Trillos et al. 2020, Thm. 2) already give the manifold upper bounds with polynomially small failure probability: $(\log n)^{3/4}/\sqrt n$ in dimension two and $(\log n/n)^{1/D}$ for $D\ge3$. The theorem’s constants depend on density bounds, not a modulus of continuity; approximation in total variation and closedness of the bounded-displacement coupling condition give the same conclusion for merely bounded densities bounded away from zero. In dimension one, cutting the circle and applying the empirical distribution inequality with the Lipschitz inverse distribution function gives $O(\sqrt{\log n/n})$. The torus proves sharpness of the two-dimensional exponent for the class, not a lower bound for every density.

# AI Usage

OpenAI Dot developed the support and confidence characterization and the reduction from the torus to planar matching, and identified the earlier transportation theorems used here.

# AI Reviewers

An independent OpenAI Dot review checked both support obstructions, the Hall coupling, the confidence threshold and the torus reduction against the stated matching bound. No human or machine-checked formal proof is claimed.





Fill, James Allen, and Lachlan Ewen MacDonald. 2025. “Disintegration Theorem for Multifunctions, with Applications to Empirical Wasserstein Distances and Average-Case Statistical Bounds.” <https://arxiv.org/abs/2507.01236>.





García Trillos, Nicolás, Moritz Gerlach, Matthias Hein, and Dejan Slepčev. 2020. “Error Estimates for Spectral Convergence of the Graph Laplacian on Random Geometric Graphs Toward the Laplace–Beltrami Operator.” *Foundations of Computational Mathematics* 20.





García Trillos, Nicolás, and Dejan Slepčev. 2015. “On the Rate of Convergence of Empirical Measures in $\infty$-Transportation Distance.” *Canadian Journal of Mathematics* 67: 1358–83. <https://doi.org/10.4153/CJM-2014-044-6>.





Jylhä, Heikki, and Tapio Rajala. 2016. “$L^\infty$ Estimates in Optimal Mass Transportation.” *Journal of Functional Analysis* 270. <https://doi.org/10.1016/j.jfa.2015.12.019>.





Leighton, F. Thomson, and Peter Shor. 1989. “Tight Bounds for Minimax Grid Matching with Applications to the Average Case Analysis of Algorithms.” *Combinatorica* 9: 161–87.




