::: slopquestion
If the cliques are "sequential' in chromatically equivalent chordal graphs $G$ and $H$ then there is an edge that satisfies Question 1.
:::

Let $P(G;q)$ denote the chromatic polynomial and $(q)_r=q(q-1)\cdots(q-r+1)$, with $(q)_0=1$. The source [@dong] defines sequential graphs by gluing cliques successively, each new clique identified along a clique of the preceding one. Its general Question 1 was already refuted in the source by a pair of graphs on nineteen vertices. We address its separately posed Conjecture 1 for sequential graphs.

::: theorem
**Theorem 1**. *If sequential chordal graphs $G,H$ have the same chromatic polynomial $P(q)$ and at least one edge, let $k=\chi(G)=\chi(H)\ge2$. There are edges $e\in E(G)$ and $f\in E(H)$ such that $$P(G-e;q)=P(H-f;q)=P(q)\frac{q-k+2}{q-k+1}.$$ The two edges can be chosen in any prescribed maximum cliques. Moreover, $P(G/e;q)=P(H/f;q)=P(q)/(q-k+1)$.*
:::

::: proof
*Proof.* A sequential gluing presentation gives an ordered list $C_1,\dots,C_m$ of clique bags. Each vertex occurs in a nonempty interval of bag indices: a newly attached clique meets the previous graph only in the specified clique of its immediate predecessor. Every edge is in a bag. Every clique is contained in some bag, because the intervals of its vertices pairwise intersect and a finite family of pairwise intersecting intervals has a common index. Thus every maximal clique occurs among the bags. Delete redundant bags, retaining one copy of each maximal clique; running intersection is preserved on the remaining ordered list, and no edge is lost.

Put $C_0=C_{m+1}=\varnothing$. Let $C_i$ be a maximum clique of order $k\ge2$. Since maximal bags are distinct, choose $$u\in C_i\setminus C_{i-1},\qquad v\in C_i\setminus C_{i+1}.$$ If $u\ne v$, the interval property says that $u$ occurs in no earlier bag and $v$ in no later bag. Consequently $uv$ belongs only to bag $i$. If $u=v$, that vertex occurs in no other bag; choose any distinct $w\in C_i$, and then $uw$ belongs only to bag $i$. In both cases we have an edge $e$ private to $C_i$.

Write $S_j=C_j\cap C_{j+1}$. The usual clique-gluing identity is $$P(G;q)=\frac{\prod_{j=1}^m(q)_{|C_j|}}
                  {\prod_{j=1}^{m-1}(q)_{|S_j|}}.$$ It follows from counting extensions from a root bag along the path for every integer $q\ge k$. Each separator is a clique, so its injective coloring has an extension count depending only on the number of colors, by symmetry.

After deleting $e$, only bag $C_i$ changes internally, to $K_k-e$. No separator contains both endpoints (otherwise $e$ occurs in another bag). Thus every separator is still a clique, and the same counting argument, rooting at $C_i$, replaces just its factor by $P(K_k-e;q)$. By deletion--contraction, $$P(K_k-e;q)=(q)_k+(q)_{k-1}=(q)_k\frac{q-k+2}{q-k+1}.$$ The identities for integer $q\ge k$ yield the polynomial identity $P(G-e;q)=P(G;q)(q-k+2)/(q-k+1)$. The maximum clique size is the chromatic number: all bags can be colored with $k$ colors by successive extensions along the path. Since equal chromatic polynomials imply the same chromatic number, the construction in $H$ yields a matching deletion. The assertion for contractions follows from deletion--contraction in $G$ and $H$. ◻
:::

The proof also works when each graph admits a clique tree with a maximum clique of tree degree at most two: the same private-edge argument uses the one or two neighbors, and the clique-tree polynomial factorization is unchanged. For arbitrary chordal graphs the source's counterexample remains valid. No claim is made about the largest $k$ for which the unrestricted deletion property holds (Question 2).

#### Related work and priority.

The original paper [@dong] supplies the clique-gluing formula and the nineteen-vertex counterexample to its Question 1. These are not new here; the private-edge observation gives the exact answer to its later sequential conjecture. The [accepted manuscript](https://qmro.qmul.ac.uk/xmlui/bitstream/handle/123456789/98904/Fink%20Chromatically%20Equivalent%20Chordal%202024%20Accepted.pdf?sequence=2) is available in the author repository. An earlier related [MathOverflow question](https://mathoverflow.net/questions/466964/) asks about unrestricted common deletion--contraction. The author publication page and targeted literature and archive searches conducted 27 December 2026 yielded no same-scope proof. Targeted literature and public problem-corpus searches returned no exact proof; this does not establish absolute priority.

# AI Usage {#ai-usage .unnumbered}

An OpenAI research agent identified the private-edge mechanism, derived the exact deletion formula, verified the literal source hypothesis, and performed priority screening. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

OpenAI Dot independently checked the original Conjecture 1, clique-path private-edge construction, separator coloring count and deletion--contraction formulas.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
