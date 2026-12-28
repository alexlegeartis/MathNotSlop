# Original question

Two words are $k$-abelian equivalent if they have the same counts of every factor of length at most $k$. A strongly $k$-abelian $r$-th power is a word equivalent to $u^r$ for a nonempty $u$. Huova and Saarela (Huova and Saarela 2013, sec. 4, second question) asked for the number of such words of any given length. The question also appears as Question 1.6.13.2 in Néraud’s list (Néraud 2017). The separate question of counting classes that contain powers is not a new claim here (Huova and Saarela 2013; Saarela 2016).

Fix an alphabet of size $q\ge2$, $k\ge1$ and $r\ge2$. Use the de Bruijn digraph with $V=q^{k-1}$ vertices, the words of length $k-1$, and $E=q^k$ edges, the words of length $k$ directed from prefix to suffix. For $k=1$ this is one vertex with $q$ distinguishable loop types. For a word of length $N\ge k-1$ its profile consists of its prefix vertex $A$, suffix vertex $B$, and edge-count vector $d$. Two such words are equivalent exactly when their profiles agree: shorter factor counts can be recovered recursively by adding the final suffix indicator to counts of right extensions, and the same identity and its left counterpart recover prefix and suffix indicators from the factor counts.

Write $z_{BA}$ for the edge counts on the path from $B$ to $A$ obtained by appending the letters of $A$. If the root word has length $m\ge k-1$ and profile $(A,B,c)$, its $r$-th power has profile $$(A,B,rc+(r-1)z_{BA}).$$ In particular, this formula is injective on root profiles. Its modular consequence, and the sufficiency of having positive rescaled counts, are the mechanism of Huova and Saarela’s Lemma 11 (Huova and Saarela 2013). We count the profiles and evaluate the prevalence of that modular event.

# Exact count

If $r$ does not divide $N$, the count is zero. Otherwise write $m=N/r$. For $m\ge k-1$, run over vertices $A,B$ and nonnegative integer vectors $c$ of sum $m-k+1$ with divergence $\mathbf1_A-\mathbf1_B$ and connected support including $A,B$. Here divergence is outgoing minus incoming count; the zero-edge profile is allowed exactly when $A=B$. These conditions characterize Euler walks from $A$ to $B$. For each choice put $d=rc+(r-1)z_{BA}$, let $o_v$ be the outgoing $d$-degree, and let $\tau_B(d)$ count spanning arborescences directed toward $B$ in the multigraph with edge multiplicities $d$, on active vertices (edge endpoints plus $A,B$). The requested number is the sum, over the displayed profiles, of $$\frac{\tau_B(d)\prod_{v\ \mathrm{active}}(o_v-1+\mathbf1_{v=B})!}{\prod_e d_e!}.$$ The arborescence count is the directed Laplacian principal minor; loops contribute no tree edges. The formula is the classical last-exit count (Aardenne-Ehrenfest and Bruijn 1951): label all edge copies, choose the last departures from vertices other than $B$ as an arborescence, then order remaining departures arbitrarily. Each word has $\prod_e d_e!$ labelings. Empty edge multisets give one word when $A=B$. If $m<k-1\le N$, enumerate the finitely many $q^m$ roots, keep their distinct powered profiles and apply the same class-size formula to each. If $N<k-1$, all classes are singletons and the answer is $q^m$. Thus the formula covers all positive lengths.

# Exponential convergence to the limiting proportion



**Theorem 1**. *For fixed $q,k,r$ and $r\mid N$, the number of strongly $k$-abelian $r$-th powers of length $N$ equals $$q^N\bigl(r^{-(E-V)}+O(e^{-cN})\bigr)$$ for some $c>0$. The same limiting probability and exponential convergence hold for any fixed fully supported order-$(k-1)$ Markov source.*





*Proof.* Given the initial vertex $A$, lift the de Bruijn walk to states $(v,\xi)$, where $v$ is the current vertex and $\xi\in(\mathbb Z/r)^E$ records edge counts modulo $r$. The invariant state space has $\operatorname{div}\xi=\mathbf1_A-\mathbf1_v$. To reach $(w,\eta)$ from $(v,\xi)$, lift $\eta-\xi$ to integer edge counts. Their divergence is $\mathbf1_v-\mathbf1_w$ modulo $r$. A signed integer flow on a spanning tree multiplied by $r$ corrects the divergence exactly. Add a sufficiently large multiple of $r$ to every edge count; the all-edges-one vector is a circulation. The resulting connected nonnegative counts admit an Euler walk, proving irreducibility. Every return has length divisible by $r$, since the sum of count residues advances by one each step. At a constant-letter vertex, traversing its loop $r$ times returns, so the period is precisely $r$.

For each vertex and time residue class, there are $r^{E-V}$ admissible count residues. Choose the $V-1$ spanning-tree edge values to satisfy divergence, and a remaining loop edge to satisfy the sum. The other $E-V$ variables are free, even when $r$ is composite. If the base chain has stationary law $\pi$, assigning equal mass $\pi(v)/r^{E-V+1}$ to each count residue in the divergence fiber at $v$ gives a stationary law on the lift, by the base stationarity equations. The $r$-step chain restricted to each cyclic class is finite, irreducible and aperiodic. It converges exponentially to stationarity conditioned on that class. In particular, conditional stationary residues at any vertex and time residue are uniform.

For terminal vertex $B$, the required count residue is $(r-1)z_{BA}$. It has the correct divergence and sum modulo $r$ because $r\mid N$. Summing over $B$, its probability is therefore $r^{-(E-V)}+O(e^{-cN})$. Every strongly $k$-abelian power meets this residue condition. Conversely, if all observed edge counts exceed $r+(r-1)(k-1)$, the residue condition gives a positive integer root count vector $c=[d-(r-1)z_{BA}]/r$ with the right sum and divergence. It has connected support and therefore yields a root Euler walk. Under IID uniform sampling each edge count passes this fixed threshold except with exponentially small probability, by counting occurrences in disjoint length-$k$ blocks. For a fixed fully supported Markov source, from each state the desired edge can be reached within a $k$-step block with probability bounded below; conditional binomial domination gives the same exponential bound. This proves the claimed proportions. ◻



For a unary alphabet all words at lengths divisible by $r$ are powers, so the same formula holds trivially. We do not address avoidance or longest avoiding words. Exact class-size methods and their links to de Bruijn graphs are existing work (Karhumäki et al. 2017); the determinant count and convergence argument above give an alternative presentation.

# Related Work and Priority

Peter Graham (2026) answered Huova and Saarela’s whole-word counting question in a preprint dated 11 December and registered on 12 December 2026, before the present note was posted. His Theorem 1 and Sections 2–4 give a rational generating function, the same residual-support criterion (Lemma 1), and the same limiting proportion. His proof of Lemma 2 explicitly contracts total variation by a fixed factor per block; together with the binomial tail estimate this also gives exponentially fast convergence for the uniform source. Graham notes on p. 2 that earlier class-size formulas yield a sum over eligible classes. The present note gives an alternative determinant evaluation of that sum and states the exponential convergence result for all fully supported Markov sources of order $k-1$. This last formulation is not stated in Graham’s preprint.

#### AI Usage.

OpenAI Dot located the original counting question, developed the finite count and de Bruijn residue argument, checked related results, and drafted the note.

#### AI Reviewers.

An independent OpenAI Dot mathematical pass checked the exact question, the Euler-trail count, the composite-modulus residue fibers, irreducibility and period, and sufficiency of the residue test outside the exponentially small exception.





Aardenne-Ehrenfest, T. van, and N. G. de Bruijn. 1951. “Circuits and Trees in Oriented Linear Graphs.” *Simon Stevin* 28: 203–17.





Huova, Mari, and Aleksi Saarela. 2013. “Strongly $k$-Abelian Repetitions.” In *Combinatorics on Words*, 8079:161–68. Lecture Notes in Computer Science. <https://doi.org/10.1007/978-3-642-40579-2_18>.





Karhumäki, Juhani, Svetlana Puzynina, Michaël Rao, and Markus A. Whiteland. 2017. “On Cardinalities of $k$-Abelian Equivalence Classes.” *Theoretical Computer Science* 658: 190–204. <https://doi.org/10.1016/j.tcs.2016.06.010>.





Néraud, Jean. 2017. “Ten Conferences WORDS: Open Problems and Conjectures.” <https://arxiv.org/abs/1705.04055>.





Saarela, Aleksi. 2016. “Equivalence Relations Defined by Numbers of Occurrences of Factors.” *Fundamenta Informaticae* 145 (3): 385–97. <https://doi.org/10.3233/FI-2016-1367>.





Graham, Peter. 2026. “Counting words equivalent to powers.” Zenodo, version 1. <https://doi.org/10.5281/zenodo.25123254>.
