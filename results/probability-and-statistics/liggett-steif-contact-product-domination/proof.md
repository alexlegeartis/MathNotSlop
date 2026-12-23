# Original questions

On a graph $G$, the symmetric contact process heals at rate one and sends infection at rate $\lambda$ independently in each direction across each edge. Write $\bar\nu_\lambda^G$ for its upper invariant law and $\nu_\rho^G$ for independent Bernoulli sites of density $\rho$. Liggett and Steif ask whether an infection rate can be chosen so that

> “$\bar\nu_\lambda$ stochastically dominates $\nu_\rho$?” *[Liggett and Steif, §8, Question 4, p. 242](https://www.numdam.org/article/AIHPB_2006__42_2_223_0.pdf#page=20); (Liggett and Steif 2006)*

Their quantifier is every $\rho<1$ on a bounded-degree graph. Question 3 asks whether $\bar\nu_\lambda^G$ percolates at some finite $\lambda$ on a bounded-degree graph whose independent site threshold is less than one. The 2005 preprint poses both in its [§8, p. 25](https://arxiv.org/pdf/math/0504530#page=25).

# Result and proof



**Theorem 1**. *Let $G$ be countable with maximum degree at most $D<\infty$ and all components infinite. For $\Delta>0$ define $$g=e^{-\Delta}(1-e^{-\lambda\Delta})^D,\qquad
 q=1-(1-g)^{1/(2D)},\qquad p=q^2.$$ If $p\ge3/4$, then $\bar\nu_\lambda^G\succeq\nu_{\theta(p)}^G$, where $$\theta(p)=1-\left(\frac{1-p+\sqrt{1-p}}{p}\right)^2.$$ For each fixed $D$ and $\rho<1$, one finite infection rate suffices for all such $G$.*





*Proof.* *Contour lines.* Choose a spanning tree of each component and a cyclic ordering $s_v$ of the tree neighbors at each vertex $v$. The permutation of directed tree edges given by $(u,v)\mapsto(v,s_v(u))$ has no finite orbit. Indeed, a closed walk in a tree crosses the cut of each edge equally often in both directions. At any vertex visited in a finite orbit, its sets of arrival and departure neighbors would therefore be the same. The permutation maps one set to the other by $s_v$, so that nonempty set would be all the neighbors. Iterating this observation would place the entire infinite tree in that orbit.

The orbits are thus disjoint abstract copies of $\mathbb Z$. Let $\pi(a)$ be the head of the edge at position $a$ on its line. Then $\pi(a)$ and $\pi(a+1)$ are adjacent. Each real vertex $v$ has $d_T(v)$ copies, where $d_T(v)$ is its tree degree. Choose a representative $i(v)$ for each $v$.

*Independent certificates.* In slab $[k\Delta,(k+1)\Delta)$ call $(v,k)$ good when $v$ does not heal and sends an arrow to each tree neighbor. Good indicators are independent over $(v,k)$, since each outgoing arrow process has only one source, and have probabilities $g_v=e^{-\Delta}(1-e^{-\lambda\Delta})^{d_T(v)}\ge g$.

For each copy $a$ of $v$ in slab $k$, draw two independent Bernoulli$(q)$ bits $I_{a,k},O_{a,k}$. The probability $s=1-(1-q)^{2d_T(v)}$ that some bit at $(v,k)$ is one is at most $g$. Force $(v,k)$ good if any bit is one; otherwise declare it good with probability $(g_v-s)/(1-s)$. Realize the Poisson marks with their ordinary conditional law given this good indicator, independently for each slab and source, and use untouched independent marks on nontree edges. The contact process thus has the usual graphical law, and every bit set to one certifies goodness. The two bits have different roles on adjacent slabs: put $$W_{a,k}=I_{a,k-1}O_{a,k}.$$ The entire field $W$ is iid Bernoulli$(p)$ because every labeled bit is used just once, even when the real vertex represented by a position repeats.

On each abstract line start at $\eta_0\equiv1$ and let $$\eta_{k+1}(a)=W_{a,k+1}\max\{\eta_k(a),\eta_k(a+1)\}.$$ Start the real process fully infected. For the first step, $W_{a,1}=1$ certifies no healing at $\pi(a)$ in slab 0, so that vertex is still infected. Thereafter an occupied virtual site comes with $W=1$. If an occupied predecessor $b\in\{a,a+1\}$ is used for $\eta_{k+1}(a)=1$, the bits $O_{b,k}$ and $I_{a,k}$ certify no healing at both endpoints throughout slab $k$ and, for $b=a+1$, an arrow from $\pi(b)$ to $\pi(a)$. For $b=a$ persistence suffices. Induction gives $$\xi_{k\Delta}(\pi(a))\ge \eta_k(a)\qquad(k\ge1)$$ for the real process $\xi$.

*Upper-law comparison.* By Definition 3.5 and Theorem 3.8 of Ráth and Valesin (Ráth and Valesin 2022), the upper limit of this exact one-dimensional oriented site process stochastically dominates independent Bernoulli$(\theta(p))$ sites. The abstract lines are independent and their product upper limit has the same domination. Restrict to the distinct representatives $i(v)$. The finite-time inequality passes to the limit for increasing cylinder functions, using the convergence of the contact process from full occupancy to $\bar\nu_\lambda^G$. This proves the claimed stochastic domination. Taking $\Delta=(\log\lambda)/\lambda$ for $\lambda>1$ yields $g\to1$ and $\theta(p)\to1$ at fixed $D$. ◻



For Question 3 take a density between the independent site threshold and one, and apply the domination to the increasing event that an infinite occupied component exists. For disconnected graphs, apply the comparison on the union of the infinite components, since finite components do not affect that event. A finite component is absorbed in all zeros and would prevent positive product domination on the *whole* graph, so its exclusion in Theorem <a href="#t" data-reference-type="ref" data-reference="t">1</a> is necessary. We do not settle Question 5, which asks for the fixed-rate half-line benchmark.

# Related Work

Liggett and Steif proved lower domination on the lattice and the half-line, and on graphs that can be decomposed into vertex-disjoint rays by deleting edges (Liggett and Steif 2006, Theorem 1.1 and §3). The contour lines here are abstract and may revisit a vertex; the two-role coupling makes their site marks jointly independent despite that overlap. The oriented site comparison itself is the established theorem of Ráth and Valesin (Ráth and Valesin 2022, Theorem 3.8); their lattice spread-out percolation theorem addresses a different question. Van den Berg and Bethuelsen (Berg and Bethuelsen 2018) established space-time domination on certain subsets and graphs; the conclusion here is for a single time on all vertices. Bethuelsen and Forsström (Bethuelsen and Forsström 2025, Theorem 1.3) address Poisson representability, not this lower domination.

# AI Usage

OpenAI Dot developed the spanning-tree contour decomposition and the independent two-role slab coupling, located the matching oriented-site theorem and drafted the proof.

# AI Reviewers

A separate OpenAI Dot review checked the exact 2005/2006 questions, the contour permutation, independence and coupling of the slab certificates, the first update, weak-limiting comparison and the finite-component exception.





Berg, Jacob van den, and Stein Andreas Bethuelsen. 2018. “Stochastic Domination in Space-Time for the Contact Process.” *Random Structures & Algorithms* 53 (2): 221–40. <https://doi.org/10.1002/rsa.20766>.





Bethuelsen, Stein Andreas, and Malin Palö Forsström. 2025. “Mixing for Poisson Representable Processes and Consequences for the Ising Model and the Contact Process.” arXiv:2501.14445. <https://arxiv.org/abs/2501.14445>.





Liggett, Thomas M., and Jeffrey E. Steif. 2006. “Stochastic Domination: The Contact Process, Ising Models and FKG Measures.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 42 (2): 223–43. <https://doi.org/10.1016/j.anihpb.2005.04.002>.





Ráth, Balázs, and Daniel Valesin. 2022. “On the Threshold of Spread-Out Contact Process Percolation.” *Annales de l’Institut Henri Poincaré, Probabilités Et Statistiques* 58 (3): 1806–48. <https://doi.org/10.1214/21-AIHP1214>.




