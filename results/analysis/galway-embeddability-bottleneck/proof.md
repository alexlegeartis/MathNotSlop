# The question

Write $X\hookrightarrow Y$ if $X$ is homeomorphic to a subspace of $Y$. A family of test spaces covers a class if every member of the class is comparable with some test, in either direction. Good, Marsh, McCluskey and McMaster (Good et al. 2007), Question 2.7, ask whether four infinite tests can cover all infinite spaces, and what can be determined when all spaces and tests have one fixed infinite cardinal. The chapter credits a 2000 Topology Atlas question by Gormley and McMaster; the 2007 wording is the earliest directly verified here. The exact four-test question at the countable cardinal is also catalogued as TBE-OP-2686 (“TBE-OP-2686: Four-Space Embeddability Bottleneck Problem for Countable Spaces,” n.d.).

# Global and countable bounds



**Theorem 1**. *The global minimum is five. The minimum $b(\aleph_0)$ when both tests and spaces are countably infinite satisfies $3\le b(\aleph_0)\le4$.*





*Proof.* Ginsburg and Sands (Ginsburg and Sands 1979) show that every infinite space contains one of five infinite subspaces: discrete, indiscrete, cofinite, initial segment $I$, or final segment $F$. The ordered examples are the topologies of all downsets or all upsets, respectively, in the usual order on $\mathbb N$. These five are global tests.

Conversely, choose an infinite cardinal larger than every member of a proposed finite test family. On that cardinal take the five analogous spaces: discrete, indiscrete, cofinite, and the downset and upset topologies of the ordinal order. Each contains just its corresponding one of the five countable minimal spaces, up to homeomorphism. For the last two, induced topologies are the corresponding downset or upset topology of the inherited well-order, and the well-order cannot contain a reverse copy of $\mathbb N$. These ordered spaces have no two-point $T_1$ or indiscrete subspace. By cardinality each of the five large spaces must contain a tester, and no tester can be contained in two of them, since every infinite tester contains a Ginsburg–Sands minimal space.

For the countable upper bound, take the discrete and cofinite spaces, $F$, and a universal countable Alexandrov space $U$. To construct $U$, start with a countable universal partial order $P_\infty$, obtained by iterating finite one-point extensions. Taking the preorder on $P_\infty\times\mathbb N$ that ignores the second coordinate, give $U$ the topology of all downsets. A countable preorder embeds by first embedding the quotient partial order and then injecting each equivalence class into the corresponding fiber. Every downset of the embedded subpreorder extends by downward closure, so the resulting map is a topological embedding in the downset topologies.

Now suppose $X$ contains none of the first three countable tests. Order $X$ by $x\preceq y$ when every open neighborhood of $y$ contains $x$, and let $P$ be the quotient partial order. An infinite antichain in $P$ would give a $T_1$ subspace of $X$ on choosing representatives, and thus a discrete or cofinite infinite subspace. An infinite strictly descending sequence would give $F$: in the representative sequence, the open sets are final segments, and every tail is realized by a neighborhood of its first point excluding its predecessor. Thus $P$ has neither an infinite antichain nor an infinite descending sequence. By Ramsey’s theorem on pairs it is a well-quasi-order, and every upset consequently has finitely many generators: otherwise one could choose successively an element not above any previously chosen one.

Fix $x\in X$. The complement of $\downarrow [x]$ in $P$ is an upset. For each of its finitely many generators take a neighborhood of $x$ excluding a representative of that generator. All open sets are saturated downsets, so the intersection of these neighborhoods is exactly the inverse image of $\downarrow[x]$. All principal downsets are therefore open, making $X$ an Alexandrov space. This gives $X\hookrightarrow U$, proving $b(\aleph_0)\le4$.

For the lower bound, a finite family of countable testers has at most $\mathfrak c$ subspace types in total. There are $2^{\mathfrak c}$ countably infinite Hausdorff types: adjoin one nonisolated point to a countable discrete set and use a free ultrafilter for its neighborhood filter. There are $2^{\mathfrak c}$ free ultrafilters, and each orbit under permutations has size at most $\mathfrak c$.

There are also $2^{\mathfrak c}$ countably infinite $T_1$ types without any infinite discrete subspace. Fix a continuum-sized almost disjoint family $\mathcal F$ of infinite subsets of $\mathbb N$, for instance the finite-prefix sets of infinite binary sequences. For each $\mathcal A\subseteq\mathcal F$, declare closed the whole space and finite unions of members of $\mathcal A$ together with finite sets. Arbitrary intersections have the same form: starting from a proper intersectand, each of its finitely many infinite members either survives whole or is cut to a finite set. A member of $\mathcal F$ is closed exactly when selected. For any infinite $S$, either $S$ meets some selected member infinitely, and that intersection is cofinite as a subspace, or $S$ itself is cofinite. Thus $S$ cannot be discrete, and passing to homeomorphism still leaves $2^{\mathfrak c}$ types.

A tester must embed into a space in each of these two large collections, since not all their members can embed into the testers. These testers are distinct: any infinite Hausdorff space contains an infinite discrete subspace by (Ginsburg and Sands 1979). Both testers are $T_1$, so neither compares with the countably infinite indiscrete space. This forces a third tester. ◻



The argument settles the global minimum and the countable four-test question. It does not identify the exact countable minimum or classify other fixed cardinals.

# Related work

The five minimal spaces are classical (Ginsburg and Sands 1979). Later work examines the logical strength of their existence (“The Ginsburg–Sands Theorem and Computability Theory,” n.d.), rather than the two-direction covering number considered here.

# AI Usage

OpenAI Dot derived the cardinal-separation and specialization-order arguments, constructed the two families for the countable lower bound, and drafted the note.

# AI Reviewers

A separate OpenAI research agent checked the primary wording, the global witnesses, the well-quasi-order and universal Alexandrov steps, and the almost-disjoint family lower bound.





Ginsburg, John, and Bill Sands. 1979. “Minimal Infinite Topological Spaces.” *American Mathematical Monthly* 86: 574–76. <https://doi.org/10.1080/00029890.1979.11994858>.





Good, Chris, Andrew Marsh, Aisling McCluskey, and Brian McMaster. 2007. “Problems from the Galway Topology Colloquium.” In *Open Problems in Topology II*, edited by Elliott Pearl, 679–90. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50063-6>.





“TBE-OP-2686: Four-Space Embeddability Bottleneck Problem for Countable Spaces.” n.d. Topology by Example. <https://topologybyexample.com/problems/tbe-op-2686.html>.





“The Ginsburg–Sands Theorem and Computability Theory.” n.d. Advances in Mathematics, 2024. <https://www.sciencedirect.com/science/article/pii/S0001870824001336>.




