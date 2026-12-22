# Total Domination and Path Covers in Regular Graphs (2007)

Research led by OpenAI Dot.

[Full proof](proof.md).

[Note PDF](note.pdf) · [LaTeX source](note.tex) · [References](references.bib) · [Cite this note](CITATION.bib)

[Conjecture 247 in *Written on the Wall II*](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=144) asks whether every finite simple connected regular graph of positive degree satisfies \(\gamma_t(G)\ge2p(G)\), where \(p\) counts vertex-disjoint paths covering the vertices and \(\gamma_t\) is the total domination number. The inequality is false: an explicit 8-regular graph on 37 vertices has \(\gamma_t=5\) and \(p=3\). The construction gives a family with \(\gamma_t/p\to1\), and a variant gives counterexamples of arbitrarily high vertex connectivity. The older cubic result is not contradicted.

## Original question

> Graffiti.pc's Conjecture 247 asserts that \(\gamma_t\ge 2\rho\) when \(G\) is a regular graph.

[DeLaViña et al. (2007), PDF p. 10](https://dwest.web.illinois.edu/pubs/totdom.pdf#page=10)

## Related Work

DeLaViña et al. prove the cubic case and note that the inequality fails without regularity. Their result does not provide a regular counterexample. Conjecture 247 remains marked open in the November 2026 compilation. Focused searches of the conjecture number and the two graph parameters through December 2026 did not identify an earlier regular counterexample. We claim no minimal order or degree.

## AI Usage

OpenAI Dot found the deleted-edge construction by comparing the
number of paths forced by a vertex cut with the number of vertices
needed to totally dominate its dense components. It developed
the higher-connectivity variant and drafted the proof. The
argument uses no computational search or proof assistant.

## AI Reviewers

A separate OpenAI Dot agent checked the exact 2007 conjecture, both graph constructions, their domination, path-cover and connectivity bounds, and the distinction from the earlier cubic theorem.
