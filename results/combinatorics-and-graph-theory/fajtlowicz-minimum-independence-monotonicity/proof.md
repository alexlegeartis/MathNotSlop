::: slopquestion
Is it true that "$b(D^*)$ is smaller or equal to $b(G)$"? And: "I think that lemma (\*) is also true for the function $b(D)$."
:::

# Proof

For a nonincreasing graphic degree list $D$, write $b(D)=\min\{\alpha(G):d(G)=D\}$ and write $H(D)$ for the Havel--Hakimi reduction: remove the largest degree and decrement that many of the remaining largest degrees, then sort. One list dominates another if both have the same sum and every nonincreasing initial partial sum of the former is at least that of the latter. The two questions on p. 37 of [@faj] ask whether $b(H(D))\le b(D)$ and whether $E$ dominating $F$ implies $b(E)\ge b(F)$. The second refers to the established residue inequality (\*) on p. 36.

#### Construction.

For all integers $m\ge4$ put $$\begin{aligned}
D_m&=(m+1,m^{[m-1]},m-1,2,2),\\
F_m&=((m-1)^{[m-1]},m-2,2,1),\\
E_m&=((m-1)^{[m]},1,1),
\end{aligned}$$ where bracketed exponents indicate repetitions. We prove that $H(D_m)=F_m$, that $E_m$ dominates $F_m$, and that $$b(D_m)=b(E_m)=2<3=b(F_m).$$

Start with the complete bipartite graph $K_{2,m}$ and append one new pendant vertex adjacent to one vertex in the side of size $m$. The resulting graph is bipartite and has clique number exactly two; its complement has degree list $D_m$ and independence number two. This degree list is not that of a complete graph, so $b(D_m)=2$. Its largest degree $m+1$ is removed by a Havel--Hakimi reduction, followed by decrements of all remaining entries except one of the two $2$'s. This gives exactly $F_m$.

Suppose a realization of $F_m$ has independence number at most two. Its complement $J$ is triangle-free, has $m+2$ vertices, and has degrees $$(m,m-1,3,2^{[m-1]}).$$ Choose a vertex $x$ of degree $m$. Its neighborhood is an independent set, and there is only one vertex outside this neighborhood other than $x$. Therefore every neighbor of $x$ has degree at most two: it can be adjacent only to $x$ and that one vertex. But there are two distinct other vertices of degree greater than two (degrees $m-1$ and $3$, both $3$ when $m=4$). They cannot both be nonneighbors of $x$. This contradiction proves $b(F_m)\ge3$.

Equality follows from an explicit realization of the complement. In $K_{2,m}$ choose $a$ in the side of size two and distinct vertices $v,w$ in the side of size $m$. Delete $av$ and add $wv$. The new degree list is exactly $(m,m-1,3,2^{[m-1]})$, and the clique number is three: there is only one edge within either bipartition class, and $v,w$ together with the other original vertex in the side of size two form a triangle. Its complement realizes $F_m$ with independence number three. This proves the claimed exact value and refutes the first question.

Finally, $K_m\sqcup K_2$ realizes $E_m$ with independence number two, which is also a lower bound since the list is not complete. The list $E_m$ is obtained from $F_m$ by raising the $m$-th entry from $m-2$ to $m-1$ and lowering the next from $2$ to $1$. Thus it dominates $F_m$, although $b(E_m)=2<3=b(F_m)$. This refutes the second question with the same construction. For example $m=4$ yields $$(5,4,4,4,3,2,2),\quad (3,3,3,2,2,1),\quad
(3,3,3,3,1,1).$$

#### Relation to the residue.

The original conjecture 69, $r(D)\le b(D)$, and monotonicity of the residue $r$ under dominance were proved by Favaron, Mahéo and Saclé [@fms]; see also Griggs and Kleitman [@gk]. Triesch's generalization [@tr] concerns elimination sequences rather than $b$. In particular, those inequalities are unaffected by our counterexamples. The question of the gap $b(D)-r(D)$ is also distinct; for unigraphs Barrus [@bar] established the bound one and asked whether a universal additive bound exists. We do not settle that question. The nearby 2022 result of Hiller on arbitrary lay-off sequences [@ods] establishes a residue law, not either proposed monotonicity of $b$.

Priority screening found no exact earlier answer to the two p. 37 questions in the consulted sources. We do not claim absolute historical firstness.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent read Fajtlowicz's source, carried out exploratory labeled-graph enumeration, discovered the general complement construction, and derived the noncomputational proof. Priority searches included the current SLOP catalog, the complete Left to Solve and VibeMathed exports, Evidence Press releases and targeted mathematical-literature searches. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the degree multiplicities, Havel--Hakimi reduction, forced triangle, exact rewiring realization, and partial-sum dominance. No human peer review or machine proof verification is claimed.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
