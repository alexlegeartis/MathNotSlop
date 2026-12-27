::: slopquestion
For every finite graph $G$ without isolated vertices, is $\gamma^{\prime}(G)\leq\alpha(G)$?
:::

# Statement

All graphs are finite, simple and isolate-free. Write $\gamma(G)$ for the minimum cardinality of a dominating set and $\alpha(G)$ for the maximum cardinality of an independent set. The inverse domination number $\gamma'(G)$ is the least cardinality of a dominating set disjoint from *some minimum* dominating set.

**Theorem.** For every integer $r\geq1$ there is a connected graph $G_r$ on $14r$ vertices with a unique minimum dominating set and $$\gamma(G_r)=3r,\qquad
  \gamma'(G_r)=4r,\qquad
  \alpha(G_r)=3r+2.$$ In particular $r=3$ gives a counterexample on $42$ vertices and $135$ edges, and the ratio $\gamma'(G_r)/\alpha(G_r)$ tends to $4/3$.

# An eight-vertex gadget

Take $A=\{0,4\}$, $B=\{1,2,3,6\}$ and $C=\{5,7\}$. Define $H$ by the four edges joining every vertex of $A$ to every vertex of $C$, and the two paths $$0-6-3-4,\qquad 5-2-1-7.$$ There are no other edges. Thus $H$ is a $K_4$ with opposite edges each replaced by a path of length three. The classes $A,B,C$ partition $V(H)$. Call a set *rainbow* if it meets all three classes (it may contain multiple vertices of a class).

**Gadget properties.** We have $\alpha(H)=\gamma(H)=3$, every rainbow dominating set has at least four vertices, and for every $U\subset V(H)$ $$\#\{L\in\{A,B,C\}: L\subset N_H[U]\}\leq |U|.
 \tag{1}$$ Here $N_H[U]$ is the union of closed neighborhoods of $U$.

Indeed, an independent set cannot meet both $A$ and $C$. It meets at most one vertex of each of the two edges induced by $B$. If it takes both vertices of $A$, it cannot take either internal vertex of the path between them (and similarly for $C$). Hence its size is at most three; $\{1,3,5\}$ attains three.

To dominate both internal vertices of either path, a set must contain an internal vertex of that path or both of its endpoints. Therefore a dominating set of size two would have to contain exactly one internal vertex of each path: taking both endpoints of either path leaves nothing to dominate the other path's internal vertices. With one internal vertex selected from each path and no endpoint selected, a nonadjacent endpoint on each path remains undominated. The triple $\{0,1,3\}$ dominates, proving $\gamma(H)=3$. A rainbow triple takes one vertex of each class. Its single vertex from $B$ lies on just one path, whereas domination of the internal vertices of the other path would require taking both endpoints of that path. But a rainbow triple takes only one. Hence no rainbow triple dominates.

For (1), the cases $|U|=0$ and $|U|\geq3$ are immediate. For $|U|=2$, domination of all three classes would contradict $\gamma(H)=3$. For $|U|=1$, the closed neighborhood of an endpoint contains the opposite endpoint class, but neither the whole of its own class nor the whole of $B$. The closed neighborhood of an internal vertex contains no whole class. This proves (1).

# Amplification

Take $r$ disjoint copies $H_j$ of $H$, $1\leq j\leq r$. Give each of their $3r$ classes its own label $\ell=(j,L)$, where $L\in\{A,B,C\}$. Add two disjoint cliques $P=\{p_\ell\}$ and $D=\{d_\ell\}$, each with one vertex per label. In addition to the clique edges and the edges of the $H_j$, add the edge $p_\ell d_\ell$ and join $d_\ell$ to all the vertices of class $\ell$. There are no other edges. This defines the connected graph $G_r$.

The set $D$ dominates $G_r$ and has size $3r$. To prove it is the unique minimum, let $X$ be any dominating set, and suppose $S=\{\ell:d_\ell\notin X\}$ is nonempty. For each $j$, let $S_j$ be the labels in $S$ belonging to $H_j$. Every vertex of those classes must be dominated by $X\cap V(H_j)$, because its only neighbor outside $H_j$ is the missing $d_\ell$. By (1), $$|X\cap V(H_j)|\geq |S_j|.$$ Furthermore, for any $\ell\in S$, the vertex $p_\ell$ can be dominated only by $X\cap P$, since $d_\ell$ is absent. Thus $X$ contains at least one vertex of $P$. Adding these disjoint contributions yields $$|X|\geq(3r-|S|)+|S|+1=3r+1.$$ If $S$ is empty then $X$ contains $D$, and equality $|X|=3r$ forces $X=D$. This proves uniqueness and $\gamma(G_r)=3r$.

Now let $T$ dominate $G_r$ and be disjoint from $D$. Its restriction $T_j$ to each $H_j$ dominates $H_j$, so $|T_j|\geq3$. If $|T_j|=3$, it misses a label $\ell$ in that copy, and $d_\ell$ then forces $p_\ell\in T$: the other clique vertices of $D$ are all absent, and no vertex of another class is adjacent to $d_\ell$. Therefore, counting vertices of $P$ separately for their respective copies, $$|T_j|+|T\cap\{p_{(j,A)},p_{(j,B)},p_{(j,C)}\}|\geq4.$$ Summing yields $|T|\geq4r$. Equality is achieved by taking $\{0,1,3\}$ in every copy and $p_{(j,C)}$ for every $j$. These triples dominate the copies and meet classes $A,B$; the selected $P$ vertices dominate $P$ and the remaining $d_\ell$ of class $C$. Consequently $\gamma'(G_r)=4r$.

Both $P$ and $D$ contribute at most one vertex to an independent set, and every $H_j$ contributes at most three. Equality is attained by choosing $\{1,3,5\}$ in each copy together with $d_{(1,A)}$ and $p_{(1,B)}$. The triple misses $A$ and the two extra vertices have distinct labels, so the set is independent. This proves $\alpha(G_r)=3r+2$ and the theorem.

# Earlier work

Kulli and Sigarkanti [@ks] introduced inverse domination in 1991 and asserted the inequality as Theorem 1. Their final cardinality comparison uses an independent set together with vertices from the minimum dominating set; those added vertices need not be independent. Domke, Dunbar and Markus [@ddm Conjecture 1, p. 150] explicitly identified an error in the original proof and formulated the conjecture. They use $\beta_0$ for the independence number, and the preceding definition requires a minimum, rather than merely inclusion-minimal, dominating set. Krop, McDonald and Puleo [@kmp Theorems 1.1--1.2 and Corollary 1.3] proved $\gamma'(G)\leq3\alpha(G)/2-1$ for noncliques and the conjecture for $\gamma(G)\leq5$ or $|V(G)|\leq16$. Our family does not reach that upper bound.

For clarity, the proof of Theorem 1.3 in the 2025 survey [@jsr] does not establish the minimum-based conjecture. It starts with an arbitrary maximal independent set, which need not be a minimum dominating set. Moreover, even if it is minimum, the asserted cardinality comparison with a dominating set in its complement need not hold: for the center of the star $K_{1,t}$, $t\geq2$, every dominating set in its complement must contain all $t$ leaves. Our example refutes the original standard definition. The author-uploaded 1991 reprint confirms the original minimum-based definition and inequality.

In August 2016 V. R. Kulli recalled a prize he had offered in 2013 for settling the conjecture (US\$200 and a gold medal; [author’s announcement, 25 August 2016](https://www.researchgate.net/post/Give_an_example_of_a_graph_G_such_that_the_inverse_domination_number_of_G_is_greater_than_the_independence_number_of_G)). This is a historical statement, not a claim about a current award or eligibility.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent derived the colored domination reduction, found the eight-vertex gadget using exact finite enumeration, recognized its subdivided-K4 structure, and gave the direct proof and infinite-family construction. Exact enumeration was an exploratory tool, not a logical premise of the proof. Primary sources and recent problem databases were searched before and after the construction. A current literature and problem-corpus search found no earlier valid proof or counterexample of the original conjecture; this does not establish absolute priority. No human peer review is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the human proof and exactly replayed all subsets of the eight-vertex gadget. A separate Lean 4.8.0 development verifies the 42-vertex counterexample, including arbitrary subsets and their cardinalities, simplicity, symmetry and absence of isolated vertices. The Lean file compiles without `sorry`; the finite local calculations use `native_decide` (`Lean.ofReduceBool`). The infinite family has the elementary proof above. No human peer review is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
